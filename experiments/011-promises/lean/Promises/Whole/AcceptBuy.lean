/-
  Instruction 1, the other direction: the program accepts every honest buy.

  `Buy.lean` says what an accepted buy does. This file says that an honest buy is accepted: if the curve shows a good
  state, the buyer signed and has the SOL, and the curve still has the coins, then the program runs to its end, the
  chain changes, and the buyer gets exactly the coins of the rules for exactly the SOL they sent.
-/
import Promises.Whole.Buy
import Promises.Whole.Accept
import Promises.Whole.PayIn
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.SplTransport
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallLinked
open LeanSVM.Verify.MathSpecs (StackRoom)
open LeanSVM.Verify.ConstructivePdaTransferAuto (pdaTransferInputs)
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-! ## What the payment leaves as it was -/

/-- `m` does not change which program runs, keeps no snapshot, and stays inside the limit for new account data. -/
def KeepsRest {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t → t.callerProgramId = s.callerProgramId ∧
  (s.cpiBaselineMem = none → t.cpiBaselineMem = none) ∧ (s.txDataAllocated ≤ MAX_TX_DATA_ALLOC → t.txDataAllocated ≤ MAX_TX_DATA_ALLOC)

namespace KeepsRest
theorem bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : KeepsRest m)
    (hk : ∀ a, KeepsRest (k a)) : KeepsRest (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (bind_ok_iff ..).mp run
  have x := hm _ _ _ first
  have y := hk a _ _ _ rest
  exact ⟨y.1.trans x.1, fun h => y.2.1 (x.2.1 h), fun h => y.2.2 (x.2.2 h)⟩
theorem stack (n : UInt64) : KeepsRest (stackAlloc n) := fun _ _ _ run => by
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp run; exact ⟨rfl, id, id⟩
theorem meta' (p : Ptr) (acc : AccountView) (w g : UInt8) : KeepsRest (CPI.writeMeta p acc w g) := fun _ _ _ run => by
  have stores := (writeMeta_ok run).2
  unfold storeU64 rawStoreU64 storeU8 rawStoreU8 at stores
  cases stores; exact ⟨rfl, id, id⟩
theorem info (p : Ptr) (acc : AccountView) : KeepsRest (CPI.writeAccountInfo p acc) := fun _ _ _ run => by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at run
  cases run; exact ⟨rfl, id, id⟩
theorem instruction (a b c d e f : UInt64) : KeepsRest (CPI.writeInstruction a b c d e f) := fun _ _ _ run => by cases run; exact ⟨rfl, id, id⟩
theorem store32 (p off : UInt64) (v : UInt32) : KeepsRest (storeU32 p off v) := fun _ _ _ run => by cases run; exact ⟨rfl, id, id⟩
theorem store64 (p off v : UInt64) : KeepsRest (storeU64 p off v) := fun _ _ _ run => by cases run; exact ⟨rfl, id, id⟩
theorem call (args : CpiCallArgs) : KeepsRest (sysInvokeSignedC args.ixPtr args.infosPtr args.infosLen args.seedsPtr
    args.seedsLen >>= fun rc => SolanaM.require (rc == 0) rc) := fun _ _ _ run => by
  have step := cpi_require_rc0_elim (err := id) run
  unfold sysInvokeSignedC at step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  rename_i fit
  refine ⟨rfl, fun none_ => ?_, fun _ => UInt64.not_lt.mp fun more => fit (by simp [more])⟩
  simp [none_]
end KeepsRest

theorem rest_systemTransfer (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) :
    KeepsRest (CPI.systemTransfer sysProg fromAcc toAcc lamports) := by
  unfold CPI.systemTransfer
  exact (KeepsRest.stack _).bind fun buf => (KeepsRest.store32 _ _ _).bind fun _ =>
    (KeepsRest.store64 _ _ _).bind fun _ => (KeepsRest.meta' _ _ _ _).bind fun _ =>
    (KeepsRest.meta' _ _ _ _).bind fun _ => (KeepsRest.info _ _).bind fun _ =>
    (KeepsRest.info _ _).bind fun _ => (KeepsRest.instruction _ _ _ _ _ _).bind fun _ =>
    KeepsRest.call ⟨buf, buf + 72, 2, 0, 0⟩

/-- The network still knows an account when its first 88 bytes did not change. -/
theorem slot_kept {s t : SvmState} {acc : AccountView} {x : Bool} (h : AgaveAuto.CallerSlotConsistent s acc x)
    (slots : t.callerSlots = s.callerSlots) (lo : STACK_MEM_HI.toNat ≤ acc.toNat) (fits : acc.toNat + 88 ≤ 2 ^ 64)
    (same : ∀ y : UInt64, acc.toNat ≤ y.toNat → y.toNat < acc.toNat + 88 → t.mem y = s.mem y) :
    AgaveAuto.CallerSlotConsistent t acc x := by
  have kp : (AccountView.keyPtr acc).toNat = acc.toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have ep : (acc + ABI.accIsExecutableOffset).toNat = acc.toNat + 3 :=
    u64_add_toNat_noWrap (b := ABI.accIsExecutableOffset) (by change _ + 3 < _; omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have key (m m' : Ptr → UInt8) (eq : ∀ y : UInt64, acc.toNat ≤ y.toNat → y.toNat < acc.toNat + 88 → m y = m' y) :
      memReadBytes m (AccountView.keyPtr acc) 32 = memReadBytes m' (AccountView.keyPtr acc) 32 := by
    have a := memReadBytes_32_eq_pubkeyToBytes { s with mem := m } (AccountView.keyPtr acc)
    have b := memReadBytes_32_eq_pubkeyToBytes { s with mem := m' } (AccountView.keyPtr acc)
    refine a.trans (Eq.trans (congrArg pubkeyToBytes ?_) b.symm)
    exact readPubkey_eq_of_memEqRange (by omega) fun y hy => eq y (by have := hy.1; omega) (by have := hy.2; omega)
  refine ⟨fun yes => ?_, ?_⟩
  · obtain ⟨high, zero, none_⟩ := h.1 yes
    refine ⟨high, (same _ (by omega) (by omega)).trans zero, ?_⟩
    unfold cpiNoProgramRecord at none_ ⊢
    rw [slots, key _ _ same]; exact none_
  · rcases h.2 with empty | ⟨cs, found, ex, kk, lam, at_, _⟩
    · exact .inl (slots.trans empty)
    · refine .inr ⟨cs, by rw [slots, key _ _ same]; exact found, ex, kk, lam, by rw [slots]; exact at_, fun m' hm => ?_⟩
      exact key _ _ fun y a b => hm y (by omega)

/-- What the token program asks for still holds after a step that changed none of the five accounts. -/
theorem inputs_kept {s t : SvmState} {tp qv qm dt au : AccountView} {amt : UInt64} {dec : UInt8}
    (I : TransferInputsGeneral s tp qv qm dt au amt dec) (hand : t.cpiHandler = s.cpiHandler)
    (rights : t.callerSlotPrivileges = s.callerSlotPrivileges) (linked : t.linkedCalleeProgs = s.linkedCalleeProgs)
    (slots : t.callerSlots = s.callerSlots) (budget : t.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (base : t.cpiBaselineMem = none)
    (aT : AccMemUnchanged t s tp 88) (aV : AccMemUnchanged t s qv 253) (aM : AccMemUnchanged t s qm 170)
    (aD : AccMemUnchanged t s dt 253) (aA : AccMemUnchanged t s au 88) : TransferInputsGeneral t tp qv qm dt au amt dec := by
  have I' : TransferInputsGeneral { s with txDataAllocated := t.txDataAllocated } tp qv qm dt au amt dec := by
    obtain ⟨⟩ := I
    constructor <;> first | exact budget | assumption
  have high : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have w {a : AccountView} {n : UInt64} {x : Bool} (kept : AccMemUnchanged t s a n) (long : 88 ≤ n.toNat)
      (sp : WireAuto.CpiBufAuto.inAccMem a n.toNat) (h : AgaveAuto.CallerSlotConsistent s a x) : AgaveAuto.CallerSlotConsistent t a x := by
    have lo := sp.1
    have up := sp.2
    exact slot_kept h slots (by omega) (by omega) fun y a b => kept y ⟨a, by omega⟩
  exact SplTransport.transfer_after_writes I' hand rfl rights linked slots (fun h => absurd h (by simp [base]))
    (w aV (by decide) I.sourceSpan I.sourceSlotOk) (w aM (by decide) I.mintSpan I.mintSlotOk) (w aD (by decide) I.destSpan I.destSlotOk)
    (w aA (by decide) I.authoritySpan I.authSlotOk) aT aV aM aD aA

/-! ## The steps of a buy -/

/-- The program's numbers give a result for every buy of at least one coin that leaves enough, for a coin of any kind and in
any stage. -/
theorem anyBuy_accepts {vSol vTok v0 b l : UInt64} {m : SvmState} (room : StackRoom m 8) {s : State} (g : Good s)
    (h0 : v0.toNat = s.cfg.v0) (hb : b.toNat = s.cfg.feeBps)
    (hv : vSol.toNat = s.vSol) (ht : vTok.toNat = s.vTok) (small : s.vSol + l.toNat < 2 ^ 64)
    (some_ : 0 < buyCoins s l.toNat) (left : minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l.toNat) :
    ∃ q, anyBuy (stageByte s.pool) (gradByte s.cfg.graduates) v0 b vSol vTok l m = .ok q m := by
  have high := vTok.toNat_lt
  have lt := (buy_facts g some_ left).1
  unfold anyBuy
  rw [early_bytes]
  by_cases e : s.early
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = true from decide_eq_true e]
    simp only [↓reduceIte]
    have bc : buyCoins s l.toNat = l.toNat * s.cfg.rate := ite_eq_left e
    have r := rate_goal g.ok e.2
    have v1 := g.ok.v0Low
    have eH : half.toNat = HALF := by decide
    have q : MathSpecs.floorMulDiv l.toNat half.toNat v0.toNat = buyCoins s l.toNat := by
      unfold MathSpecs.floorMulDiv
      rw [h0, eH, bc, ← r, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨x, m₁, hx, val, _⟩ := TxForward.fwd_mulDiv64 l half v0 m
      (fun z => by rw [z] at h0; have : (0 : UInt64).toNat = 0 := rfl; omega) (by rw [q]; omega) room
    have same : m₁ = m := ((Math.mulDiv64_ok_iff ..).mp hx.run).2.2
    subst same
    have val := val.trans q
    have rest : (vTok - x).toNat = s.vTok - buyCoins s l.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), ht, val]
    refine ⟨⟨vSol + l, vTok - x, x, 0, 0⟩, ?_⟩
    unfold goalBuy
    refine andThen hx.run ?_
    refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ (by omega)).run ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [val]; exact some_)))) ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))) ?_
    · rw [rest, eH, ← (early_gaps e).2.2]; exact left
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ (by rw [hv]; exact small)).run ?_
    rfl
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = false from decide_eq_false e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hg := least_word e
    generalize leastOf (stageByte s.pool) (gradByte s.cfg.graduates) = least at hg ⊢
    have bn : bpsNow s = b.toNat := (ite_eq_right e).trans hb.symm
    have bc : buyCoins s l.toNat = coinsFor s.vSol s.vTok (net b.toNat l.toNat) := by rw [← bn]; exact ite_eq_right e
    have hnet := (Matches.shares l b (by rw [hb]; exact g.ok.fee)).1
    have nl : net b.toNat l.toNat ≤ l.toNat := Nat.sub_le ..
    have sum : (vSol + (l - feeOf l b)).toNat = s.vSol + net b.toNat l.toNat :=
      (u64_add_toNat_noWrap (by rw [hv, hnet]; omega)).trans (by rw [hv, hnet])
    have low := g.solPos e
    have gross : MathSpecs.floorMulDiv (l - feeOf l b).toNat vTok.toNat (vSol + (l - feeOf l b)).toNat = buyCoins s l.toNat := by
      rw [sum, hnet, ht, bc]; rfl
    obtain ⟨x, m₁, hx, val, _⟩ := TxForward.fwd_mulDiv64 (l - feeOf l b) vTok (vSol + (l - feeOf l b)) m
      (fun e => by rw [e] at sum; have : (0 : UInt64).toNat = 0 := rfl; omega) (by rw [gross]; omega) room
    have same : m₁ = m := ((Math.mulDiv64_ok_iff ..).mp hx.run).2.2
    subst same
    have val : x.toNat = buyCoins s l.toNat := val.trans gross
    have rest : (vTok - x).toNat = s.vTok - buyCoins s l.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), ht, val]
    refine ⟨⟨vSol + (l - feeOf l b), vTok - x, x, feeOf l b - feeOf l b / 5, feeOf l b / 5⟩, ?_⟩
    unfold quoteBuy
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ (by rw [hv, hnet]; omega)).run ?_
    refine andThen hx.run ?_
    refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ (by omega)).run ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [val]; exact some_)))) ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))) ?_
    · rw [rest, hg]; exact left
    rfl

/-- Writing the curve ends well when the two fee sums fit. -/
theorem keep_accepts {u : SvmState} {cur : Ptr} {q : Quote}
    (fc : (u.readU64 (cur + (ABI.accDataOffset + oCreatorFees))).toNat + q.creator.toNat < 2 ^ 64)
    (fp : (u.readU64 (cur + (ABI.accDataOffset + oPadFees))).toNat + q.pad.toNat < 2 ^ 64) :
    ∃ post, keep cur q u = .ok () post ∧ post.stackSp = u.stackSp := by
  refine ⟨((((u.writeU64 (cur + (ABI.accDataOffset + oVSol)) q.vSol).writeU64 (cur + (ABI.accDataOffset + oVTok)) q.vTok).writeU64
    (cur + (ABI.accDataOffset + oCreatorFees)) (u.readU64 (cur + (ABI.accDataOffset + oCreatorFees)) + q.creator)).writeU64
    (cur + (ABI.accDataOffset + oPadFees)) (u.readU64 (cur + (ABI.accDataOffset + oPadFees)) + q.pad)), ?_, rfl⟩
  unfold keep
  refine andThen (a := u.readU64 (cur + (ABI.accDataOffset + oCreatorFees))) (t := u) rfl ?_
  refine andThen (a := u.readU64 (cur + (ABI.accDataOffset + oPadFees))) (t := u) rfl ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fc).run ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fp).run ?_
  rfl

/-! ## An honest buy -/

/-- The accounts of a buy, in the order the client sends them; `true` = the transaction may write it. -/
def buyAccounts (buyer curve authority mint vault coins : Pubkey) : List TxAccMeta :=
  [⟨buyer, true⟩, ⟨curve, true⟩, ⟨authority, false⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨coins, true⟩, ⟨splTokenProgId, false⟩,
    ⟨systemProgId, false⟩]

/-- An honest buy for `l` lamports that asks for at least `min` coins, sent to the curve at `k` that shows `s`. -/
structure HonestBuy (c : Chain) (progId k authority mint vault buyer coins : Pubkey) (signers : List Pubkey) (ix : ByteArray)
    (l min : UInt64) (bump : UInt8) (s : State) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ buyAccounts buyer k authority mint vault coins, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the eight accounts are eight different accounts -/
  once : ((buyAccounts buyer k authority mint vault coins).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the buyer signed -/
  signed : buyer ∈ signers
  /-- the instruction data is 17 bytes: the number 1, the lamports, the fewest coins the buyer accepts -/
  size : ix.size = 17
  opcode : byteArrayRead ix 0 = 1
  amount : byteArrayReadU64 ix 1 = l
  limit : byteArrayReadU64 ix 9 = min
  /-- the payment is worth at least the smallest part of a coin (a millionth) -/
  something : 0 < buyCoins s l.toNat
  /-- the buy leaves as many coins in the formula as the stage asks for -/
  left : minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l.toNat
  /-- the buyer asks for no more coins than the rules give -/
  price : min.toNat ≤ buyCoins s l.toNat
  /-- the buyer pays from a plain wallet: an account of the system program, without data, that is not a program -/
  wallet : (c.acctOrEmpty buyer).owner = systemProgId ∧ (c.acctOrEmpty buyer).data.size = 0 ∧ (c.acctOrEmpty buyer).executable = false
  /-- the wallet has the SOL -/
  funds : l.toNat ≤ (c.acctOrEmpty buyer).lamports.toNat
  /-- the curve account is not a program (a program's account belongs to a loader, never to this program) -/
  curvePlain : (c.acctOrEmpty k).executable = false
  /-- the coin and the vault are those written in the curve account -/
  itsMint : byteArrayReadPubkey (c.acctOrEmpty k).data 8 = mint
  itsVault : byteArrayReadPubkey (c.acctOrEmpty k).data 40 = vault
  /-- the vault's authority is the address derived from "curv", the curve account and the bump written in it (`launch`
  checks it) -/
  itsBump : byteArrayRead (c.acctOrEmpty k).data 1 = bump
  derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority
  offCurve : ConcreteIsOffCurvePda authority
  /-- the coin: an initialized mint of the token program with 6 decimals (`launch` checks it) -/
  mintOwner : (c.acctOrEmpty mint).owner = splTokenProgId
  mintSize : (c.acctOrEmpty mint).data.size = 82
  mintInit : byteArrayRead (c.acctOrEmpty mint).data 45 = 1
  mintDecimals : byteArrayRead (c.acctOrEmpty mint).data 44 = 6
  /-- the vault is a usable account of the coin that belongs to the authority and has no delegate (`launch` checks it) -/
  vaultOk : ∃ v, Usable c mint vault v ∧ v.splOwner = authority ∧ v.splDelegateOpt = 0
  /-- the account that receives the coins: a usable account of the coin (it may belong to anybody) -/
  coinsOk : ∃ a, Usable c mint coins a
  /-- the lamports of the curve, the payment and 100 SOL together fit in 64 bits (all SOL there is fits 30 times) -/
  room : (c.acctOrEmpty k).lamports.toNat + l.toNat + 100000000000 < 2 ^ 64

section
variable {c : Chain} {progId k authority mint vault buyer coins : Pubkey} {signers : List Pubkey} {ix : ByteArray} {l min : UInt64}
  {bump : UInt8} {s : State}

theorem HonestBuy.setup (h : HonestBuy c progId k authority mint vault buyer coins signers ix l min bump s) :
    LocalTxSetup c (buyAccounts buyer k authority mint vault coins) signers ix progId :=
  ⟨h.sizes, show 8 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

/-- The vault holds the coins that are bought, and the creator's held coins are not among them. -/
theorem vault_enough (g : Good s) {n : Nat} (some_ : 0 < buyCoins s n) (left : minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s n) :
    buyCoins s n + (s.held - s.taken) ≤ s.vault := by
  have := (buy_facts g some_ left).1
  have := g.coins
  have := gap_le_min s.cfg.graduates s.pool
  omega

/-- The rules accept the buy, and say what it costs and gives. -/
theorem rules_accept_buy {n : Nat} (some_ : 0 < buyCoins s n) (left : minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s n) :
    ∃ t, step s (.buy n) = some t ∧ t.sol = s.sol + n := ⟨_, ite_eq_left ⟨some_, left⟩, rfl⟩

/-- The program runs to its end. -/
theorem buy_runs (h : HonestBuy c progId k authority mint vault buyer coins signers ix l min bump s) {rent : Nat} (g : Good s)
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) :
    ∃ post, entrypoint ACC_MEM_LO h.setup.slots.sPre = .ok () post := by
  generalize hS : h.setup = S
  clear hS
  obtain ⟨V, ⟨uV, hV, stV, exV⟩, ownV, deV⟩ := h.vaultOk
  obtain ⟨H, uH, hH, stH, exH⟩ := h.coinsOk
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have kA := acctOrEmpty_eq hA
  have itsMint := h.itsMint
  have itsVault := h.itsVault
  have itsBump := h.itsBump
  have roomL := h.room
  have plainA := h.curvePlain
  rw [kA] at itsMint itsVault itsBump roomL plainA
  rw [itsVault, uV] at hv
  injection hv with hv
  subst hv
  have L {i : Nat} (hi : i < 8) : i < (buyAccounts buyer k authority mint vault coins).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have f2 := S.facts 2 (L (by decide))
  have f3 := S.facts 3 (L (by decide))
  have f4 := S.facts 4 (L (by decide))
  have f5 := S.facts 5 (L (by decide))
  have f6 := S.facts 6 (L (by decide))
  have f7 := S.facts 7 (L (by decide))
  have e0 : S.slots.acct ⟨0, L (by decide)⟩ = c.acctOrEmpty buyer := S.acct_eq ⟨0, L (by decide)⟩ buyer
  have e1 : S.slots.acct ⟨1, L (by decide)⟩ = A := (S.acct_eq ⟨1, L (by decide)⟩ k).trans kA
  have e3 : S.slots.acct ⟨3, L (by decide)⟩ = c.acctOrEmpty mint := S.acct_eq ⟨3, L (by decide)⟩ mint
  have e4 : S.slots.acct ⟨4, L (by decide)⟩ = V := (S.acct_eq ⟨4, L (by decide)⟩ vault).trans (acctOrEmpty_eq uV)
  have e5 : S.slots.acct ⟨5, L (by decide)⟩ = H := (S.acct_eq ⟨5, L (by decide)⟩ coins).trans (acctOrEmpty_eq uH)
  have hSU : SUPPLY = 1000000000000000 := rfl
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  have q1 : m.readU64 (p 1 + (ABI.accDataOffset + oVSol)) = byteArrayReadU64 A.data 104 := by
    rw [dataW]; exact (f1.readU64 oVSol (by rw [e1, zA]; decide)).trans (by rw [e1]; rfl)
  have q2 : m.readU64 (p 1 + (ABI.accDataOffset + oVTok)) = byteArrayReadU64 A.data 112 := by
    rw [dataW]; exact (f1.readU64 oVTok (by rw [e1, zA]; decide)).trans (by rw [e1]; rfl)
  have q3 : m.readU64 (p 1 + (ABI.accDataOffset + oCreatorFees)) = byteArrayReadU64 A.data 120 := by
    rw [dataW]; exact (f1.readU64 oCreatorFees (by rw [e1, zA]; decide)).trans (by rw [e1]; rfl)
  have q4 : m.readU64 (p 1 + (ABI.accDataOffset + oPadFees)) = byteArrayReadU64 A.data 128 := by
    rw [dataW]; exact (f1.readU64 oPadFees (by rw [e1, zA]; decide)).trans (by rw [e1]; rfl)
  have M := sh.more _ hA
  have r1 (o : UInt64) (fit : o.toNat + 1 ≤ 216) : m.readU8 (p 1 + (ABI.accDataOffset + o)) = byteArrayRead A.data o.toNat := by
    rw [dataW]; exact (f1.readU8 o (by rw [e1, zA]; exact fit)).trans (by rw [e1])
  have r8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : m.readU64 (p 1 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    rw [dataW]; exact (f1.readU64 o (by rw [e1, zA]; exact fit)).trans (by rw [e1])
  have qS := (r1 oStage (by decide)).trans M.stage
  have qG := (r1 oGraduates (by decide)).trans M.graduates
  have qB := (congrArg UInt64.toNat (r8 oFeeBps (by decide))).trans M.fee
  have qV := (congrArg UInt64.toNat (r8 oV0 (by decide))).trans M.v0
  have vmax : gapSol s.cfg s.pool ≤ 100000000000 := by
    have := g.ok.v0High
    unfold gapSol; split <;> omega
  have nf := net_fee (bpsNow_le g.ok) l.toNat
  have cov := g.covered
  have vlo := g.vSolLow
  have room8 : StackRoom m 8 := S.room (by decide)
  obtain ⟨q, hq⟩ := anyBuy_accepts (l := l) room8 g qV qB ((congrArg UInt64.toNat q1).trans vS) ((congrArg UInt64.toNat q2).trans vT)
    (by omega) h.something h.left
  obtain ⟨_, _, _, out, _, _, _, cr, pd⟩ := anyBuy_is_the_rule g room8.1 qV qB ((congrArg UInt64.toNat q1).trans vS) ((congrArg UInt64.toNat q2).trans vT) hq
  have enoughV := vault_enough g h.something h.left
  have neV : vault ≠ coins := by
    have := h.once
    simp only [buyAccounts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.2.2.2.2.1.1
  have capV := coin.cap vault coins V H neV uV uH hV hH
  -- the SOL from the buyer's wallet to the curve account
  have ready : SystemCall.Ready S.slots m := by
    refine ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, unlinked_nil, rfl, fun i _ => ?_⟩
    have f := S.facts i.val i.isLt
    refine Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat f.dataLen)) ?_
    rw [UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
  have big (i : Nat) (hi : i < 8) : (S.slots.acct ⟨i, L hi⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat :=
    h.sizes _ (List.getElem_mem (L hi))
  have grant0 : CallAccepted.Granted S.slots ⟨0, L (by decide)⟩ true true :=
    ⟨rfl, big 0 (by decide), fun _ => ⟨S.metaWritable ⟨0, L (by decide)⟩ rfl, by rw [e0]; exact h.wallet.2.2⟩, fun _ => h.signed⟩
  have grant1 : CallAccepted.Granted S.slots ⟨1, L (by decide)⟩ true false :=
    ⟨rfl, big 1 (by decide), fun _ => ⟨S.metaWritable ⟨1, L (by decide)⟩ rfl, by rw [e1]; exact plainA⟩, nofun⟩
  have z0 : m.readU64 (p 0 + ABI.accDataLenOffset) = 0 := f0.dataLen.trans (by rw [e0, h.wallet.2.1]; rfl)
  have z1 : m.readU64 (p 1 + ABI.accDataLenOffset) = 216 := f1.dataLen.trans (by rw [e1, zA]; rfl)
  have l0 : m.readU64 (p 0 + ABI.accLamportsOffset) = (c.acctOrEmpty buyer).lamports := f0.lamports.trans (by rw [e0])
  have l1 : m.readU64 (p 1 + ABI.accLamportsOffset) = A.lamports := f1.lamports.trans (by rw [e1])
  have differ := S.key_ne (i := ⟨0, L (by decide)⟩) (j := ⟨1, L (by decide)⟩) (by simp)
  obtain ⟨u, hp, _⟩ := PayIn.payment_works (i := ⟨0, L (by decide)⟩) (k := ⟨1, L (by decide)⟩) (j := ⟨7, L (by decide)⟩)
    (amount := l) ready rfl f7.key grant0 grant1 differ (by change 200 < STACK_MEM_HI.toNat; decide)
    (defaultCpiHandler_satisfies_cpiPolicyNested progId) z0 (by
      refine Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat z1)) ?_
      decide) (f0.owner.trans (by rw [e0]; exact h.wallet.1))
    (Nat.le_trans h.funds (Nat.le_of_eq (congrArg UInt64.toNat l0).symm))
    (by
      have e : (S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset)).toNat = A.lamports.toNat := congrArg UInt64.toNat l1
      change (S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset)).toNat + _ < _
      omega) (show (0 : UInt64).toNat + 20480 ≤ MAX_TX_DATA_ALLOC.toNat by decide)
  have hp : CPI.systemTransfer (p 7) (p 0) (p 1) l m = .ok () u := hp
  have order {i j : Nat} (hj : j < 8) (hij : i < j) := slot_order S.bounds S.slots (fun _ => rfl) (i := i) (j := j) hij (L hj)
  have o01 : (p 0).toNat + 88 + (S.slots.acct ⟨0, L (by decide)⟩).data.size + 10240 ≤ (p 1).toNat := order (j := 1) (by decide) (by decide)
  have o12 : (p 1).toNat + 88 + (S.slots.acct ⟨1, L (by decide)⟩).data.size + 10240 ≤ (p 2).toNat := order (j := 2) (by decide) (by decide)
  have o23 : (p 2).toNat + 88 + (S.slots.acct ⟨2, L (by decide)⟩).data.size + 10240 ≤ (p 3).toNat := order (j := 3) (by decide) (by decide)
  have o34 : (p 3).toNat + 88 + (S.slots.acct ⟨3, L (by decide)⟩).data.size + 10240 ≤ (p 4).toNat := order (j := 4) (by decide) (by decide)
  have o45 : (p 4).toNat + 88 + (S.slots.acct ⟨4, L (by decide)⟩).data.size + 10240 ≤ (p 5).toNat := order (j := 5) (by decide) (by decide)
  have o56 : (p 5).toNat + 88 + (S.slots.acct ⟨5, L (by decide)⟩).data.size + 10240 ≤ (p 6).toNat := order (j := 6) (by decide) (by decide)
  have o67 : (p 6).toNat + 88 + (S.slots.acct ⟨6, L (by decide)⟩).data.size + 10240 ≤ (p 7).toNat := order (j := 7) (by decide) (by decide)
  have lo0 : ACC_MEM_LO.toNat ≤ (p 0).toNat := f0.above
  have h7 : (p 7).toNat + 88 + (S.slots.acct ⟨7, L (by decide)⟩).data.size + 10240 < 2 ^ 64 := f7.fits
  have hi7 : (p 7).toNat + 88 < 2 ^ 64 := by omega
  clear h7
  rw [e1, zA] at o12
  have size4 : (S.slots.acct ⟨4, L (by decide)⟩).data.size = 165 := by rw [e4]; exact hV.2.1
  have size5 : (S.slots.acct ⟨5, L (by decide)⟩).data.size = 165 := by rw [e5]; exact hH.2.1
  have size3 : (S.slots.acct ⟨3, L (by decide)⟩).data.size = 82 := by rw [e3]; exact h.mintSize
  have P := paid (s := m) (sys := p 7) (F := p 0) (T := p 1) rfl (S.room (k := 200) (by decide)) f7.above (Nat.le_of_lt hi7) f7.key lo0 (by omega) f1.above (by omega) (by omega)
    (by rw [show accKey m (p 0) = _ from f0.key, show accKey m (p 1) = _ from f1.key]; exact differ)
    (OwnRecord.of_bundle S.slots (i := ⟨0, L (by decide)⟩) rfl) (OwnRecord.of_bundle S.slots (i := ⟨1, L (by decide)⟩) rfl) hp
  have tables := tables_systemTransfer _ _ _ _ _ _ _ hp
  have others := rest_systemTransfer _ _ _ _ _ _ _ hp
  have far : ∀ x : UInt64, (p 1).toNat + 80 ≤ x.toNat → u.mem x = m.mem x := fun x hx => P.mem x (by omega) (by omega) (by omega)
  have sp : u.stackSp.toNat = STACK_MEM_HI.toNat - 200 := by
    rw [P.sp]; exact u64_sub_toNat_noWrap (by change 200 ≤ STACK_MEM_HI.toNat; decide)
  -- the coins from the vault to the buyer
  have input := pdaTransferInputs S (tok := ⟨6, L (by decide)⟩) (src := ⟨4, L (by decide)⟩) (mint := ⟨3, L (by decide)⟩)
    (dst := ⟨5, L (by decide)⟩) (auth := ⟨2, L (by decide)⟩) (amount := q.out) (decimals := 6) (by simp)
    (S.metaWritable ⟨4, L (by decide)⟩ rfl) (S.metaWritable ⟨5, L (by decide)⟩ rfl)
    (by
      rw [e4, e5]
      exact ⟨hV.1, h.mintOwner, hH.1, hV.2.1, h.mintSize, hH.2.1, h.mintInit, h.mintDecimals, stV, stH, hV.2.2, hH.2.2,
        coin.plain _ _ uV hV, coin.plain _ _ uH hH, ownV, Or.inl (by rw [deV]; decide), by rw [out, av]; omega,
        by rw [out]; omega, exV, exH⟩)
  have input' := inputs_kept (t := u) input P.hand P.rights tables.1 P.slots (others.2.2 (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide))
    (others.2.1 rfl) (fun x hx => far x (by have : (p 6).toNat ≤ x.toNat := hx.1; omega)) (fun x hx => far x (by have : (p 4).toNat ≤ x.toNat := hx.1; omega))
    (fun x hx => far x (by have : (p 3).toNat ≤ x.toNat := hx.1; omega)) (fun x hx => far x (by have : (p 5).toNat ≤ x.toNat := hx.1; omega))
    (fun x hx => far x (by have : (p 2).toNat ≤ x.toNat := hx.1; omega))
  have keyAt (i : Nat) (hi : (p i).toNat + 88 < 2 ^ 64) : (AccountView.keyPtr (p i)).toNat = (p i).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have k1 := keyAt 1 (by omega)
  have k2 := keyAt 2 (by omega)
  have seedIs : readPubkey u (AccountView.keyPtr (p 1)) = k :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => P.mem x (by have := hx.1; omega) (by have := hx.1; omega) (by have := hx.2; omega)).trans f1.key
  have authIs : readPubkey u (AccountView.keyPtr (p 2)) = authority :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => far x (by have := hx.1; omega)).trans f2.key
  have b1 : u.readU8 (p 1 + (ABI.accDataOffset + 1)) = bump := by
    have at_ : (p 1 + (ABI.accDataOffset + 1)).toNat = (p 1).toNat + 89 :=
      u64_add_toNat_noWrap (b := ABI.accDataOffset + 1) (by change _ + 89 < _; omega)
    refine (far _ (by omega)).trans ?_
    change m.readU8 (p 1 + (ABI.accDataOffset + 1)) = bump
    rw [dataW]; exact (f1.readU8 1 (by rw [e1, zA]; decide)).trans (by rw [e1]; exact itsBump)
  obtain ⟨w, hu, tp⟩ := tokenTransferCheckedSigned_exec_ok_general input' (tag := tag) (seed := AccountView.keyPtr (p 1)) (bump := bump)
    ⟨by rw [sp]; decide, by rw [sp]; omega⟩ f1.keySpan (by rw [others.1]; exact rfl)
    (by rw [seedIs, others.1, show accKey u (S.slots.slotPtr 2) = authority from authIs]; exact h.derived)
    (by rw [show accKey u (S.slots.slotPtr 2) = authority from authIs]; exact h.offCurve)
  -- the fee fields of the curve account are still what they were
  have field (off : UInt64) (o1 : 88 ≤ off.toNat) (o2 : off.toNat + 8 ≤ 224) : w.readU64 (p 1 + off) = m.readU64 (p 1 + off) := by
    have e : (p 1 + off).toNat = (p 1).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have d4 : (AccountView.dataPtr (p 4) + 64).toNat = (p 4).toNat + 152 := by
      have a := dataPtr_toNat_of_lt (a := p 4) (by omega)
      rw [u64_add_toNat_noWrap (by rw [a]; change _ + 64 < _; omega), a]; rfl
    have d5 : (AccountView.dataPtr (p 5) + 64).toNat = (p 5).toNat + 152 := by
      have a := dataPtr_toNat_of_lt (a := p 5) (by omega)
      rw [u64_add_toNat_noWrap (by rw [a]; change _ + 64 < _; omega), a]; rfl
    have sv : SpanValid (p 1 + off) 8 := by
      rw [SpanValid, WireAuto.CpiBufAuto.inAccMem, e]
      exact ⟨by omega, by change _ + 8 < _; omega⟩
    refine (WireAuto.readU64_of_unchanged sv (tp.unchanged sv fun x hx y => ?_)).trans
      (readU64_eq_of_memEqRange (by omega) fun x hx => far x (by have := hx.1; omega))
    unfold inSpan at hx
    rcases y with y | y
    · have y : inSpan (AccountView.dataPtr (p 4) + 64) 8 x := y
      unfold inSpan at y; omega
    · have y : inSpan (AccountView.dataPtr (p 5) + 64) 8 x := y
      unfold inSpan at y; omega
  have pt := parts (fee (bpsNow s) l.toNat)
  have fl := fee_le (bpsNow_le g.ok) l.toNat
  obtain ⟨z, kept, zsp⟩ := keep_accepts (u := w) (cur := p 1) (q := q)
    (by rw [field _ (by decide) (by decide), q3, cF, cr]; omega) (by rw [field _ (by decide) (by decide), q4, pF, pd]; omega)
  have lv := level_after_signed input' (by change (p 4).toNat + _ + _ + _ < _; omega) (by change (p 5).toNat + _ + _ + _ < _; omega)
    ⟨by rw [sp]; decide, by rw [sp]; omega⟩ (by rw [sp]; decide) (by omega) (by omega) hu
  obtain ⟨post, last⟩ := watch_answers (s := z) (p 1) false ⟨by rw [zsp]; exact lv.room, by rw [zsp]; exact lv.top, by rw [zsp]; exact lv.even⟩
  refine ⟨post, ?_⟩
  have len17 : (TxBuilderAuto.ixSlice S.slots).len = 17 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have i1 := (S.ixWord 1 (by rw [h.size]; decide)).trans h.amount
  have i9 := (S.ixWord 9 (by rw [h.size]; decide)).trans h.limit
  have next (i : Nat) (hi : i < 8) := S.slots.nextCursor_at (i := i) (L hi)
  have tag0 := S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (w := 0) (by decide)
  have tag1 := S.ixTag 0 (by rw [h.size]; decide) h.opcode
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len17]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_right tag0, ite_eq_left tag1]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold buy
  refine andThen (require_succeeds _ _ _ (by rw [len17]; decide)) ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (next 2 (by decide)) ?_
  refine andThen (next 3 (by decide)) ?_
  refine andThen (next 4 (by decide)) ?_
  refine andThen (next 5 (by decide)) ?_
  refine andThen (next 6 (by decide)) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.signer_ne h.signed))) ?_
  refine andThen (requireCurve_ok f1.marker (f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl))
    (f1.owned (by rw [e1]; exact oA)) z1
    (by rw [dataW]; exact (f1.readU8 0 (by rw [e1, zA]; decide)).trans (by rw [e1]; exact bA))) ?_
  refine andThen (requireKept_ok f3.marker ((f1.readPubkey oMint (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsMint : _ = mint).trans f3.key.symm))) ?_
  refine andThen (requireKept_ok f4.marker ((f1.readPubkey oVault (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsVault : _ = vault).trans f4.key.symm))) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f2.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f5.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f6.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f7.marker, rfl⟩) ?_
  refine andThen (TxForward.fwd_checkTokenProg _ _ f6.key).run ?_
  refine andThen (TxForward.fwd_checkSystemProg _ _ f7.key).run ?_
  refine andThen (a := l) (t := m) (congrArg (fun x => SvmStep.ok x m) i1) ?_
  refine andThen (a := min) (t := m) (congrArg (fun x => SvmStep.ok x m) i9) ?_
  refine andThen (a := m.readU8 (p 1 + (ABI.accDataOffset + oStage))) (t := m) rfl ?_
  refine andThen (a := m.readU8 (p 1 + (ABI.accDataOffset + oGraduates))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oFeeBps))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oV0))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oVSol))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oVTok))) (t := m) rfl ?_
  rw [qS, qG]
  refine andThen hq ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [out]; exact h.price)))) ?_
  refine andThen hp ?_
  refine andThen (a := bump) (t := u) (congrArg (fun x => SvmStep.ok x u) b1) ?_
  refine andThen hu ?_
  exact andThen kept last
end

/-- `buy_whole`, said of a run of the program instead of a changed chain. -/
theorem buy_of_run
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 1) {post : SvmState}
    (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    (coin : Coin c k) {c' : Chain} (com : c' = commitTx c metas signers post) :
    ∃ t buyer vault coins, step s (.buy (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      (metas[0]?).map TxAccMeta.key = some buyer ∧ (metas[4]?).map TxAccMeta.key = some vault ∧ (metas[5]?).map TxAccMeta.key = some coins ∧
      (c'.acctOrEmpty buyer).lamports.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty buyer).lamports.toNat ∧
      (c'.acctOrEmpty coins).splAmount.toNat = (c.acctOrEmpty coins).splAmount.toNat + buyCoins s (byteArrayReadU64 ix 1).toNat ∧
      (∀ k' a, k' ≠ buyer → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  revert run
  generalize hb : TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup = b
  intro run
  have nd : ∀ j, b.nonDup j = true := by subst hb; exact fun _ => rfl
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [show ((1 : UInt8) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 8) (body := fun a0 pid p l => buy a0 pid p l) hBranch
  unfold buy requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h8 : 8 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 41
  obtain ⟨q, sq, hq, tail⟩ := (bind_ok_iff ..).mp hBranch
  have same := anyBuy_state hq
  subst same
  obtain ⟨_, tail⟩ := SymExec.step_require tail
  obtain ⟨⟨⟩, u, hp, tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨bump, _, hb, tail⟩ := (bind_ok_iff ..).mp tail
  cases hb
  obtain ⟨⟨⟩, w, hu, tail⟩ := (bind_ok_iff ..).mp tail
  have k1 := key_at (by omega) hk
  subst k1
  have sz : ix.size = 17 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  have am : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := ix_word bounds b (o := 1) (by omega)
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a1 := slot_at b nd (i := 1) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have mk : byteArrayReadPubkey A.data 8 = (metas[3]'(by omega)).key := by
    rw [← a1.address (o := 8) (by omega), ← a3.key]; exact hreq_4
  unfold Coin at coin
  rw [acctOrEmpty_eq hA, mk] at coin
  obtain ⟨t, st, sh', pay, more, rest⟩ := buy_core bounds b nd h8 com live hreq hreq_4 hreq_5 htokProg hsysProg hq hp hu tail g sh coin
  simp only [am] at st pay more
  exact ⟨t, _, _, _, st, sh', at_key (by omega), at_key (by omega), at_key (by omega), pay, more, rest⟩

section
variable {c : Chain} {progId k authority mint vault buyer coins : Pubkey} {signers : List Pubkey} {ix : ByteArray} {l min : UInt64}
  {bump : UInt8} {s : State}

/-- **Every honest buy is accepted, and gives what the rules say.** If the curve at `k` shows a good state and the buy is
honest, the network runs the program to its end, the chain really changes, and after it: the curve shows the next state
of the rules with exactly `l` more lamports in it, the buyer has exactly `l` lamports less and nothing else was taken,
the receiving account has exactly `buyCoins s l` more coins, which is at least the `min` that the buyer asked for, and
every account other than those four is as it was. (`coin` is what the token program keeps true of the coin; see
`CoinFacts`. The network's own fee for the transaction is outside this model.) -/
theorem buy_accepted (h : HonestBuy c progId k authority mint vault buyer coins signers ix l min bump s) {rent : Nat} (g : Good s)
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) :
    ∃ c' t, executeChainTxn c progId entrypoint (buyAccounts buyer k authority mint vault coins) signers ix = c' ∧ c' ≠ c ∧
      step s (.buy l.toNat) = some t ∧ Good t ∧ Shows c' progId k rent t ∧ t.sol = s.sol + l.toNat ∧
      (c'.acctOrEmpty buyer).lamports.toNat + l.toNat = (c.acctOrEmpty buyer).lamports.toNat ∧
      (c'.acctOrEmpty coins).splAmount.toNat = (c.acctOrEmpty coins).splAmount.toNat + buyCoins s l.toNat ∧
      min.toNat ≤ buyCoins s l.toNat ∧
      (∀ k' a, k' ≠ buyer → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  have S := h.setup
  obtain ⟨post, run⟩ := buy_runs h g sh coin
  have coin' : Coin c k := by unfold Coin; rw [h.itsMint]; exact coin
  obtain ⟨t, bu, va, co, st, sh', e0, e4, e5, pay, more, rest⟩ := buy_of_run S.bounds h.once (by rw [h.size]; decide) h.opcode run
    (fun k' _ a ha => h.live k' a ha) g rfl sh coin' rfl
  cases e0; cases e4; cases e5
  rw [h.amount] at st pay more
  have runs : executeChainTxn c progId entrypoint (buyAccounts buyer k authority mint vault coins) signers ix =
      commitTx c (buyAccounts buyer k authority mint vault coins) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (buyAccounts buyer k authority mint vault coins) signers ix progId) = .ok () post := run
    simp only [run']
  obtain ⟨t', st', sol⟩ := rules_accept_buy h.something h.left
  rw [st] at st'
  cases st'
  refine ⟨_, t, runs, ?_, st, good_step g st, sh', sol, pay, more, h.price, rest⟩
  intro same
  rw [same] at more
  have := h.something
  omega
end

/-- The instruction data that the client builds: the number 1, then the two amounts, lowest byte first. -/
def buyData (l min : UInt64) : ByteArray := ⟨((1 : UInt8) :: (u64ToLeBytes l ++ u64ToLeBytes min)).toArray⟩

/-- For every two amounts, the client's data is what `HonestBuy` asks for. -/
theorem buyData_ok (l min : UInt64) : (buyData l min).size = 17 ∧ byteArrayRead (buyData l min) 0 = 1 ∧
    byteArrayReadU64 (buyData l min) 1 = l ∧ byteArrayReadU64 (buyData l min) 9 = min := by
  refine ⟨rfl, rfl, read_back (show 1 + 8 ≤ 17 by decide) (show 17 < 2 ^ 32 by decide) ?_,
    read_back (show 9 + 8 ≤ 17 by decide) (show 17 < 2 ^ 32 by decide) ?_⟩ <;>
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
end Promises.Whole
