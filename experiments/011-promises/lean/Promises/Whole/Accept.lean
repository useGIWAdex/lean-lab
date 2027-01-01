/-
  Instruction 2, the other direction: the program accepts every honest sale.

  `Sell.lean` says what an accepted sale does. This file says that an honest sale is accepted: if the curve shows a
  good state, the seller signed, and the seller's account holds at least the coins that are sold, then the program runs
  to its end, the chain changes, and the seller gets exactly the SOL of the rules.
-/
import Promises.Whole.Sell
import Promises.Whole.AcceptClock
import LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto (TransferPost transferBalanceWrites tokenTransferChecked_exec_ok)
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-- The coins that are outside the vault always fit back on the curve. -/
theorem fits_back {s : State} (g : Good s) {n : Nat} (h : s.vault + n ≤ SUPPLY) : s.vTok + n ≤ SUPPLY + gapTok s.cfg.graduates s.pool := by
  have := g.coins; omega

/-- What a sale is worth, its fee and what is paid add up, and all of it is in the account. -/
theorem sale_paid {s : State} (g : Good s) {n : Nat} (h : s.vault + n ≤ SUPPLY) :
    pays s n + fee (bpsNow s) (worth s n) = worth s n ∧ worth s n + s.creatorFees + s.padFees ≤ s.sol ∧ worth s n ≤ s.vSol := by
  have left := (sell_leaves g (fits_back g h)).1
  have nf := net_fee (bpsNow_le g.ok) (worth s n)
  have cov := g.covered
  exact ⟨nf, by omega, by omega⟩

/-- The rules accept the sale of any coins that are outside the vault (before a goal is reached: of any whole number of
lamports' worth of them). -/
theorem rules_accept {s : State} (g : Good s) {n : Nat} (pos : 0 < n) (w : Rules.Whole s n) (h : s.vault + n ≤ SUPPLY) :
    pays s n ≤ s.sol ∧ ∃ t, step s (.sell n) = some t ∧ t.sol = s.sol - pays s n := by
  obtain ⟨a, b, _⟩ := sale_paid g h
  have paid : pays s n ≤ s.sol := by omega
  have all : 0 < n ∧ Rules.Whole s n ∧ n ≤ s.out ∧ s.vTok + n ≤ SUPPLY + gapTok s.cfg.graduates s.pool ∧ pays s n ≤ s.sol :=
    ⟨pos, w, by unfold State.out; omega, fits_back g h, paid⟩
  exact ⟨paid, _, ite_eq_left all, rfl⟩

/-- **No dead end in the numbers.** In a good state `anySell` answers for every amount of coins that is outside the
vault, for a coin of any kind and in any stage: no overflow, no refusal. (What it answers: `anySell_is_the_rule`.) -/
theorem anySell_accepts {vSol vTok v0 b n : UInt64} {m : SvmState} (room : MathSpecs.StackRoom m 8) {s : State} (g : Good s)
    (h0 : v0.toNat = s.cfg.v0)
    (hv : vSol.toNat = s.vSol) (ht : vTok.toNat = s.vTok) (w : Rules.Whole s n.toNat) (h : s.vault + n.toNat ≤ SUPPLY) :
    ∃ q, anySell (stageByte s.pool) (gradByte s.cfg.graduates) v0 b vSol vTok n m = .ok q m := by
  have fit := fits_back g h
  have left := (sale_paid g h).2.2
  have hG : GAP = 73000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  have hH : HALF = 500000000000000 := rfl
  have gl := gapTok_le s.cfg.graduates s.pool
  have eS : supply.toNat = SUPPLY := by decide
  have eH : half.toNat = HALF := by decide
  have small : vTok.toNat + n.toNat < 2 ^ 64 := by omega
  have sum : (vTok + n).toNat = vTok.toNat + n.toNat := u64_add_toNat_noWrap small
  have big := vSol.toNat_lt
  unfold anySell
  rw [early_bytes]
  by_cases e : s.early
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = true from decide_eq_true e]
    simp only [↓reduceIte]
    have wc : worth s n.toNat = n.toNat / s.cfg.rate := ite_eq_left e
    have r := rate_goal g.ok e.2
    have v1 := g.ok.v0Low
    have whole := Nat.div_add_mod n.toNat s.cfg.rate
    rw [w e, Nat.add_zero, ← wc, Nat.mul_comm] at whole
    have q1 : MathSpecs.floorMulDiv n.toNat v0.toNat half.toNat = worth s n.toNat := by
      unfold MathSpecs.floorMulDiv
      rw [h0, eH, wc, ← r, Nat.mul_comm n.toNat, Nat.mul_div_mul_left _ _ (by omega)]
    obtain ⟨x, m₁, hx, val, _⟩ := TxForward.fwd_mulDiv64 n v0 half m (by decide) (by rw [q1]; omega) room
    have same : m₁ = m := ((Math.mulDiv64_ok_iff ..).mp hx.run).2.2
    subst same
    have q2 : MathSpecs.floorMulDiv x.toNat half.toNat v0.toNat = n.toNat := by
      unfold MathSpecs.floorMulDiv
      rw [val, q1, h0, eH, ← r, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega), whole]
    obtain ⟨y, m₂, hy, val', _⟩ := TxForward.fwd_mulDiv64 x half v0 m₁
      (fun z => by rw [z] at h0; have : (0 : UInt64).toNat = 0 := rfl; omega) (by rw [q2]; exact n.toNat_lt) room
    have same : m₂ = m₁ := ((Math.mulDiv64_ok_iff ..).mp hy.run).2.2
    subst same
    have yn : y = n := UInt64.toNat_inj.mp (val'.trans q2)
    refine ⟨⟨vSol - x, vTok + n, x, 0, 0⟩, ?_⟩
    unfold goalSell
    refine andThen hx.run ?_
    refine andThen hy.run ?_
    refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr yn)) ?_
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ small).run ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))) ?_
    · rw [sum, eS]; rw [(early_gaps e).2.1] at fit; omega
    refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ (by rw [val, q1]; omega)).run ?_
    rfl
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = false from decide_eq_false e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have wc : worth s n.toNat = solFor s.vSol s.vTok n.toNat := ite_eq_right e
    have hg := gap_word e
    generalize (stageByte s.pool).toUInt64 * gapCoins = gap at hg ⊢
    have pos := g.tokPos
    have most : (supply + gap).toNat = SUPPLY + gapTok s.cfg.graduates s.pool := by rw [u64_add_toNat_noWrap (by omega), eS, hg]
    have gross : MathSpecs.floorMulDiv n.toNat vSol.toNat (vTok + n).toNat = worth s n.toNat := by rw [sum, hv, ht, wc]; rfl
    obtain ⟨x, m₁, hx, val, _⟩ := TxForward.fwd_mulDiv64 n vSol (vTok + n) m
      (fun e => by rw [e] at sum; have : (0 : UInt64).toNat = 0 := rfl; omega) (by rw [gross]; omega) room
    have same : m₁ = m := ((Math.mulDiv64_ok_iff ..).mp hx.run).2.2
    subst same
    refine ⟨⟨vSol - x, vTok + n, x - feeOf x b, feeOf x b - feeOf x b / 5, feeOf x b / 5⟩, ?_⟩
    unfold quoteSell
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ small).run ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))) ?_
    · rw [sum, most]; omega
    refine andThen hx.run ?_
    refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ (by rw [val, gross]; omega)).run ?_
    rfl

/-- Paying out of the curve account, writing the curve and the note end well when the four sums fit. -/
theorem settle_accepts {u : SvmState} {cur sel : Ptr} {q : Quote} (lv : Level u)
    (nc : cur.toNat + 224 < 2 ^ 64) (ns : sel.toNat + 80 < 2 ^ 64)
    (apart : cur.toNat + 224 ≤ sel.toNat ∨ sel.toNat + 80 ≤ cur.toNat)
    (enough : q.out.toNat ≤ (u.readU64 (cur + ABI.accLamportsOffset)).toNat)
    (fits : (u.readU64 (sel + ABI.accLamportsOffset)).toNat + q.out.toNat < 2 ^ 64)
    (fc : (u.readU64 (cur + (ABI.accDataOffset + oCreatorFees))).toNat + q.creator.toNat < 2 ^ 64)
    (fp : (u.readU64 (cur + (ABI.accDataOffset + oPadFees))).toNat + q.pad.toNat < 2 ^ 64) :
    ∃ post, (do payOut cur sel q.out; keep cur q; watch cur false) u = .ok () post := by
  have e1 : (cur + ABI.accLamportsOffset).toNat = cur.toNat + 72 := u64_add_toNat_noWrap (b := ABI.accLamportsOffset) (by change _ + 72 < _; omega)
  have e2 : (sel + ABI.accLamportsOffset).toNat = sel.toNat + 72 := u64_add_toNat_noWrap (b := ABI.accLamportsOffset) (by change _ + 72 < _; omega)
  have e3 : (cur + (ABI.accDataOffset + oCreatorFees)).toNat = cur.toNat + 208 := u64_add_toNat_noWrap (b := ABI.accDataOffset + oCreatorFees) (by change _ + 208 < _; omega)
  have e4 : (cur + (ABI.accDataOffset + oPadFees)).toNat = cur.toNat + 216 := u64_add_toNat_noWrap (b := ABI.accDataOffset + oPadFees) (by change _ + 216 < _; omega)
  let a := u.readU64 (cur + ABI.accLamportsOffset) - q.out
  let b := u.readU64 (sel + ABI.accLamportsOffset) + q.out
  let w := (u.writeU64 (cur + ABI.accLamportsOffset) a).writeU64 (sel + ABI.accLamportsOffset) b
  have r3 : w.readU64 (cur + (ABI.accDataOffset + oCreatorFees)) = u.readU64 (cur + (ABI.accDataOffset + oCreatorFees)) := by
    rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]
  have r4 : w.readU64 (cur + (ABI.accDataOffset + oPadFees)) = u.readU64 (cur + (ABI.accDataOffset + oPadFees)) := by
    rw [MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega), MemBytes.readU64_writeU64_disj _ _ _ _ (by omega) (by omega) (by omega)]
  let cf := u.readU64 (cur + (ABI.accDataOffset + oCreatorFees))
  let pf := u.readU64 (cur + (ABI.accDataOffset + oPadFees))
  let z := (((w.writeU64 (cur + (ABI.accDataOffset + oVSol)) q.vSol).writeU64 (cur + (ABI.accDataOffset + oVTok)) q.vTok).writeU64
    (cur + (ABI.accDataOffset + oCreatorFees)) (cf + q.creator)).writeU64 (cur + (ABI.accDataOffset + oPadFees)) (pf + q.pad)
  obtain ⟨post, hp⟩ := watch_answers (s := z) cur false ⟨lv.room, lv.top, lv.even⟩
  refine ⟨post, andThen (t := w) (a := ()) ?_ (andThen (t := z) (a := ()) ?_ hp)⟩
  · unfold payOut
    refine andThen (a := u.readU64 (cur + ABI.accLamportsOffset)) (t := u) rfl ?_
    refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ enough).run ?_
    refine andThen (a := u.readU64 (sel + ABI.accLamportsOffset)) (t := u) rfl ?_
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fits).run ?_
    rfl
  · unfold keep
    refine andThen (a := cf) (t := w) (congrArg (fun x => SvmStep.ok x w) r3) ?_
    refine andThen (a := pf) (t := w) (congrArg (fun x => SvmStep.ok x w) r4) ?_
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fc).run ?_
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fp).run ?_
    rfl

/-- The accounts of a sale, in the order the client sends them; `true` = the transaction may write it. -/
def saleAccounts (seller curve mint vault coins : Pubkey) : List TxAccMeta :=
  [⟨seller, true⟩, ⟨curve, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨coins, true⟩, ⟨splTokenProgId, false⟩]

/-- `k` is an ordinary, usable account of the token program for the coin `mint`: it exists, it is not frozen, and it
is not a program. -/
def Usable (c : Chain) (mint k : Pubkey) (a : ChainAcct) : Prop :=
  c.accts k = some a ∧ Holds mint a ∧ a.splState = 1 ∧ a.executable = false

/-- An honest sale of `n` coins for at least `min` lamports, sent to the curve at `k` that shows `s`. -/
structure HonestSale (c : Chain) (k mint vault seller coins : Pubkey) (signers : List Pubkey) (ix : ByteArray)
    (n min : UInt64) (s : State) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ saleAccounts seller k mint vault coins, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the six accounts are six different accounts -/
  once : ((saleAccounts seller k mint vault coins).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the seller signed -/
  signed : seller ∈ signers
  /-- the instruction data is 17 bytes: the number 2, the amount of coins, the smallest payment the seller accepts -/
  size : ix.size = 17
  opcode : byteArrayRead ix 0 = 2
  amount : byteArrayReadU64 ix 1 = n
  limit : byteArrayReadU64 ix 9 = min
  /-- something is sold -/
  pos : 0 < n.toNat
  /-- before a goal is reached: a whole number of lamports' worth of coins -/
  whole : Rules.Whole s n.toNat
  /-- the seller asks for no more than the rules pay -/
  price : min.toNat ≤ pays s n.toNat
  /-- the coin and the vault are those written in the curve account -/
  itsMint : byteArrayReadPubkey (c.acctOrEmpty k).data 8 = mint
  itsVault : byteArrayReadPubkey (c.acctOrEmpty k).data 40 = vault
  /-- the coin: an initialized mint of the token program with 6 decimals (`launch` checks it) -/
  mintOwner : (c.acctOrEmpty mint).owner = splTokenProgId
  mintSize : (c.acctOrEmpty mint).data.size = 82
  mintInit : byteArrayRead (c.acctOrEmpty mint).data 45 = 1
  mintDecimals : byteArrayRead (c.acctOrEmpty mint).data 44 = 6
  /-- the vault is a usable account of the coin (`launch` checks it; nobody can freeze it, `launch` checks that too) -/
  vaultOk : ∃ v, Usable c mint vault v
  /-- the seller's account of the coin: usable, the seller's own, with at least the `n` coins, and the seller is not
  also written in it as its own delegate (the token program then counts the delegate's allowance instead) -/
  coinsOk : ∃ a, Usable c mint coins a ∧ a.splOwner = seller ∧ n.toNat ≤ a.splAmount.toNat ∧
    (a.splDelegateOpt ≠ 1 ∨ a.splDelegate ≠ seller)
  /-- the lamports of the seller and of the curve together fit in 64 bits (all SOL there is fits 30 times) -/
  room : (c.acctOrEmpty seller).lamports.toNat + (c.acctOrEmpty k).lamports.toNat < 2 ^ 64

section
variable {c : Chain} {k mint vault seller coins progId : Pubkey} {signers : List Pubkey} {ix : ByteArray} {n min : UInt64} {s : State}

theorem HonestSale.setup (h : HonestSale c k mint vault seller coins signers ix n min s) (progId : Pubkey) :
    LocalTxSetup c (saleAccounts seller k mint vault coins) signers ix progId :=
  ⟨h.sizes, show 6 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

theorem requireCurve_ok {m : SvmState} {cur progId : Ptr} (h0 : m.mem cur = ABI.nonDupMarker)
    (h1 : m.readU8 (cur + ABI.accIsWritableOffset) ≠ 0)
    (h2 : readPubkey m (AccountView.ownerPtr cur) = readPubkey m progId)
    (h3 : m.readU64 (cur + ABI.accDataLenOffset) = 216) (h4 : m.readU8 (cur + (ABI.accDataOffset + 0)) = 1) :
    requireCurve cur progId m = .ok () m := by
  unfold requireCurve
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h0, rfl⟩) ?_
  refine andThen (TxForward.fwd_isWritable ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr h1)) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ h2).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr h3)) ?_
  refine andThen (a := m.readU8 (cur + (ABI.accDataOffset + 0))) (t := m) rfl ?_
  exact require_succeeds _ _ _ (beq_iff_eq.mpr h4)

theorem requireKept_ok {m : SvmState} {cur acc : Ptr} {off : UInt64} (h0 : m.mem acc = ABI.nonDupMarker)
    (h1 : readPubkey m (AccountView.dataPtr cur + off) = readPubkey m (AccountView.keyPtr acc)) :
    requireKept cur acc off m = .ok () m := by
  unfold requireKept
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h0, rfl⟩) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ h1).run ?_
  exact require_succeeds _ _ _ rfl

/-- The seller's coins and the vault's together are at most all the coins. -/
theorem HonestSale.cap (h : HonestSale c k mint vault seller coins signers ix n min s) {rent : Nat}
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) : s.vault + n.toNat ≤ SUPPLY := by
  obtain ⟨V, uV, hV, _⟩ := h.vaultOk
  obtain ⟨H, ⟨uH, hH, _⟩, _, enough, _⟩ := h.coinsOk
  obtain ⟨A, hA, _, _, _, _, _, _, _, _, v, hv, _, av⟩ := sh.curve
  have its := h.itsVault
  rw [acctOrEmpty_eq hA] at its
  rw [its, uV] at hv
  injection hv with hv
  subst hv
  have ne : vault ≠ coins := by
    have := h.once
    simp only [saleAccounts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.2.2.2.1.1
  have := coin.cap vault coins V H ne uV uH hV hH
  omega

/-- The program runs to its end. -/
theorem sell_runs (h : HonestSale c k mint vault seller coins signers ix n min s) {rent : Nat} (g : Good s)
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) :
    ∃ post, entrypoint ACC_MEM_LO (h.setup progId).slots.sPre = .ok () post := by
  generalize hS : h.setup progId = S
  clear hS
  obtain ⟨V, uV, hV, stV, exV⟩ := h.vaultOk
  obtain ⟨H, ⟨uH, hH, stH, exH⟩, own, enough, dele⟩ := h.coinsOk
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have kA := acctOrEmpty_eq hA
  have itsMint := h.itsMint
  have itsVault := h.itsVault
  have roomL := h.room
  rw [kA] at itsMint itsVault roomL
  rw [itsVault, uV] at hv
  injection hv with hv
  subst hv
  have L {i : Nat} (hi : i < 6) : i < (saleAccounts seller k mint vault coins).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have f2 := S.facts 2 (L (by decide))
  have f3 := S.facts 3 (L (by decide))
  have f4 := S.facts 4 (L (by decide))
  have f5 := S.facts 5 (L (by decide))
  have e1 : S.slots.acct ⟨1, L (by decide)⟩ = A := (S.acct_eq ⟨1, L (by decide)⟩ k).trans kA
  have e3 : S.slots.acct ⟨3, L (by decide)⟩ = V := (S.acct_eq ⟨3, L (by decide)⟩ vault).trans (acctOrEmpty_eq uV)
  have e4 : S.slots.acct ⟨4, L (by decide)⟩ = H := (S.acct_eq ⟨4, L (by decide)⟩ coins).trans (acctOrEmpty_eq uH)
  have cap := h.cap sh coin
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
  have room8 : MathSpecs.StackRoom m 8 := S.room (by decide)
  obtain ⟨q, hq⟩ := anySell_accepts (n := n) room8 g qV ((congrArg UInt64.toNat q1).trans vS) ((congrArg UInt64.toNat q2).trans vT) h.whole cap
  obtain ⟨_, _, _, _, _, _, out, cr, pd⟩ := anySell_is_the_rule g room8.1 qV qB ((congrArg UInt64.toNat q1).trans vS) ((congrArg UInt64.toNat q2).trans vT) hq
  have input := S.transferInputsOf (tok := ⟨5, L (by decide)⟩) (src := ⟨4, L (by decide)⟩) (mint := ⟨2, L (by decide)⟩)
    (dst := ⟨3, L (by decide)⟩) (auth := ⟨0, L (by decide)⟩) (amount := n) (decimals := 6) (by simp)
    (S.metaWritable ⟨4, L (by decide)⟩ rfl) (S.metaWritable ⟨3, L (by decide)⟩ rfl)
    (by
      rw [e3, e4]
      exact ⟨hH.1, h.mintOwner, hV.1, hH.2.1, h.mintSize, hV.2.1, h.mintInit, h.mintDecimals, stH, stV, hH.2.2, hV.2.2,
        coin.plain _ _ uH hH, coin.plain _ _ uV hV, own, dele, enough, by rw [av]; omega, exH, exV⟩)
  obtain ⟨u, hu, tp⟩ := tokenTransferChecked_exec_ok input (S.room (by decide))
    (S.accCallerSigner (i := ⟨0, L (by decide)⟩) h.signed)
  have lv := level_after input (by have := f4.fits; rw [e4, hH.2.1, show ABI.maxPermittedDataIncrease.toNat = 10240 from rfl] at this; change (S.slots.slotPtr 4).toNat + _ + _ + _ < _; omega)
    (by have := f3.fits; rw [e3, hV.2.1, show ABI.maxPermittedDataIncrease.toNat = 10240 from rfl] at this; change (S.slots.slotPtr 3).toNat + _ + _ + _ < _; omega) (S.room (by decide)) (by rw [show m.stackSp = STACK_MEM_HI from rfl]; decide) hu
  -- what the transfer does not touch: everything outside the two token accounts
  have keep8 (i : Nat) (hi : i < 2) (off : UInt64) (fit : off.toNat + 8 ≤ 88 + (S.slots.acct ⟨i, L (by omega)⟩).data.size) :
      u.readU64 (p i + off) = m.readU64 (p i + off) := by
    have fi := S.facts i (L (by omega))
    have e : (p i + off).toNat = (p i).toNat + off.toNat := u64_add_toNat_noWrap (by have := fi.fits; change (S.slots.slotPtr i).toNat + _ < _; omega)
    have sv : SpanValid (p i + off) 8 := by
      have := fi.fits; have := fi.above
      rw [SpanValid, WireAuto.CpiBufAuto.inAccMem, e]
      change _ ≤ (S.slots.slotPtr i).toNat + _ ∧ (S.slots.slotPtr i).toNat + _ + 8 < _
      omega
    have wi : FrameAuto.WithinSlot S.slots ⟨i, L (by omega)⟩ (p i + off) 8 :=
      FrameAuto.slot_subspan rfl (by unfold FrameAuto.slotSize; change _ + 8 ≤ _; omega)
    have d (j : Nat) (hj : j < 6) (two : 2 ≤ j) (sz : (S.slots.acct ⟨j, L hj⟩).data.size = 165) :
        spansDisjoint (p i + off) 8 (AccountView.dataPtr (p j) + 64) 8 :=
      FrameAuto.slots_disjoint wi (FrameAuto.slot_data_subspan (i := ⟨j, L hj⟩) (off := 64) (w := 8) rfl (by rw [sz]; decide))
        (fun e => by have := congrArg Fin.val e; change i = j at this; omega) rfl rfl
    have d4 := d 4 (by decide) (by decide) (by rw [e4]; exact hH.2.1)
    have d3 := d 3 (by decide) (by decide) (by rw [e3]; exact hV.2.1)
    refine WireAuto.readU64_of_unchanged sv (tp.unchanged sv fun x hx w => ?_)
    unfold spansDisjoint at d3 d4
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases w with w | w
    · have w : inSpan (AccountView.dataPtr (p 4) + 64) 8 x := w
      unfold inSpan at w; omega
    · have w : inSpan (AccountView.dataPtr (p 3) + 64) 8 x := w
      unfold inSpan at w; omega
  obtain ⟨whole_, allIn, _⟩ := sale_paid g cap
  have pt := parts (fee (bpsNow s) (worth s n.toNat))
  have cov := g.covered
  have small := A.lamports.toNat_lt
  have l1 : m.readU64 (p 1 + ABI.accLamportsOffset) = A.lamports := f1.lamports.trans (by rw [e1])
  have l0 : m.readU64 (p 0 + ABI.accLamportsOffset) = (c.acctOrEmpty seller).lamports := f0.lamports
  have sz1 : (S.slots.acct ⟨1, L (by decide)⟩).data.size = 216 := by rw [e1]; exact zA
  have far := S.slotDisjoint (i := ⟨1, L (by decide)⟩) (j := ⟨0, L (by decide)⟩) (by simp)
  obtain ⟨post, settled⟩ := settle_accepts lv (u := u) (cur := p 1) (sel := p 0) (q := q)
    (by have := f1.fits; rw [sz1] at this; change (S.slots.slotPtr 1).toNat + _ < _; omega)
    (by have := f0.fits; change (S.slots.slotPtr 0).toNat + _ < _; omega)
    (by
      unfold TxCommitFrame.SlotDisjoint at far; rw [sz1] at far
      have far : (S.slots.slotPtr 1).toNat + 88 + 216 + _ ≤ (S.slots.slotPtr 0).toNat ∨
        (S.slots.slotPtr 0).toNat + 88 + _ + _ ≤ (S.slots.slotPtr 1).toNat := far
      change (S.slots.slotPtr 1).toNat + _ ≤ (S.slots.slotPtr 0).toNat ∨ (S.slots.slotPtr 0).toNat + _ ≤ (S.slots.slotPtr 1).toNat; omega)
    (by rw [keep8 1 (by decide) _ (by rw [sz1]; decide), l1, out, lA]; omega)
    (by rw [keep8 0 (by decide) _ (Nat.le_trans (by decide) (Nat.le_add_right 88 _)), l0, out]; omega)
    (by rw [keep8 1 (by decide) _ (by rw [sz1]; decide), q3, cF, cr]; omega)
    (by rw [keep8 1 (by decide) _ (by rw [sz1]; decide), q4, pF, pd]; omega)
  refine ⟨post, ?_⟩
  have len17 : (TxBuilderAuto.ixSlice S.slots).len = 17 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have i1 := (S.ixWord 1 (by rw [h.size]; decide)).trans h.amount
  have i9 := (S.ixWord 9 (by rw [h.size]; decide)).trans h.limit
  have tag (w : UInt8) := S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (w := w)
  have next (i : Nat) (hi : i < 6) := S.slots.nextCursor_at (i := i) (L hi)
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len17]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_right (tag 0 (by decide)), ite_eq_right (tag 1 (by decide)),
    ite_eq_left (S.ixTag 0 (by rw [h.size]; decide) h.opcode)]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold sell
  refine andThen (require_succeeds _ _ _ (by rw [len17]; decide)) ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (next 2 (by decide)) ?_
  refine andThen (next 3 (by decide)) ?_
  refine andThen (next 4 (by decide)) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.signer_ne h.signed))) ?_
  refine andThen (TxForward.fwd_isWritable ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.writable_ne (S.metaWritable ⟨0, L (by decide)⟩ rfl)))) ?_
  refine andThen (requireCurve_ok f1.marker (f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl))
    (f1.owned (by rw [e1]; exact oA)) (f1.dataLen.trans (by rw [e1, zA]; rfl))
    (by rw [dataW]; exact (f1.readU8 0 (by rw [e1, zA]; decide)).trans (by rw [e1]; exact bA))) ?_
  refine andThen (requireKept_ok f2.marker ((f1.readPubkey oMint (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsMint : _ = mint).trans f2.key.symm))) ?_
  refine andThen (requireKept_ok f3.marker ((f1.readPubkey oVault (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsVault : _ = vault).trans f3.key.symm))) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f4.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f5.marker, rfl⟩) ?_
  refine andThen (TxForward.fwd_checkTokenProg _ _ f5.key).run ?_
  refine andThen (a := n) (t := m) (congrArg (fun x => SvmStep.ok x m) i1) ?_
  refine andThen (a := min) (t := m) (congrArg (fun x => SvmStep.ok x m) i9) ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.pos))) ?_
  refine andThen (a := m.readU8 (p 1 + (ABI.accDataOffset + oStage))) (t := m) rfl ?_
  refine andThen (a := m.readU8 (p 1 + (ABI.accDataOffset + oGraduates))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oFeeBps))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oV0))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oVSol))) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p 1 + (ABI.accDataOffset + oVTok))) (t := m) rfl ?_
  rw [qS, qG]
  refine andThen hq ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [out]; exact h.price)))) ?_
  refine andThen hu ?_
  exact settled
end

/-- `sell_whole`, said of a run of the program instead of a changed chain. -/
theorem sell_of_run
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 2) {post : SvmState}
    (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    (coin : Coin c k) {c' : Chain} (com : c' = commitTx c metas signers post) :
    ∃ t seller vault coins, step s (.sell (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      (metas[0]?).map TxAccMeta.key = some seller ∧ (metas[3]?).map TxAccMeta.key = some vault ∧ (metas[4]?).map TxAccMeta.key = some coins ∧
      (c'.acctOrEmpty seller).lamports.toNat + t.sol = (c.acctOrEmpty seller).lamports.toNat + s.sol ∧
      (c'.acctOrEmpty coins).splAmount.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty coins).splAmount.toNat ∧
      (∀ k' a, k' ≠ seller → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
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
  simp only [show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 6) (body := fun a0 pid p l => sell a0 pid p l) hBranch
  unfold sell requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h6 : 6 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 39
  obtain ⟨q, sq, hq, tail⟩ := (bind_ok_iff ..).mp hBranch
  have same := anySell_state hq
  subst same
  obtain ⟨_, tail⟩ := SymExec.step_require tail
  obtain ⟨⟨⟩, u, hu, tail⟩ := (bind_ok_iff ..).mp tail
  have k1 := key_at (by omega) hk
  subst k1
  have sz : ix.size = 17 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  have am : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := ix_word bounds b (o := 1) (by omega)
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have mk : byteArrayReadPubkey A.data 8 = (metas[2]'(by omega)).key := by
    rw [← a1.address (o := 8) (by omega), ← a2.key]; exact hreq_4
  unfold Coin at coin
  rw [acctOrEmpty_eq hA, mk] at coin
  obtain ⟨t, st, sh', pay, less, rest⟩ := sell_core bounds b nd h6 com live h_wr_0 hreq hreq_4 hreq_5 htokProg hreq_6 hq hu tail g sh coin
  have am' := am
  first
    | rw [am] at st less
    | (simp only [am] at st less)
  exact ⟨t, _, _, _, st, sh', at_key (by omega), at_key (by omega), at_key (by omega), pay, less, rest⟩

section
variable {c : Chain} {k mint vault seller coins progId : Pubkey} {signers : List Pubkey} {ix : ByteArray} {n min : UInt64} {s : State}

/-- **Every honest sale is accepted, and pays what the rules say.** If the curve at `k` shows a good state and the sale
is honest, the network runs the program to its end, the chain really changes, and after it: the curve shows the next
state of the rules, the seller has exactly `pays s n` more lamports and exactly `n` fewer coins, and every account
other than those four is as it was. (`coin` is what the token program keeps true of the coin; see `CoinFacts`.) -/
theorem sell_accepted (h : HonestSale c k mint vault seller coins signers ix n min s) {rent : Nat} (g : Good s)
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) :
    ∃ c' t, executeChainTxn c progId entrypoint (saleAccounts seller k mint vault coins) signers ix = c' ∧ c' ≠ c ∧
      step s (.sell n.toNat) = some t ∧ Good t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty seller).lamports.toNat = (c.acctOrEmpty seller).lamports.toNat + pays s n.toNat ∧
      (c'.acctOrEmpty coins).splAmount.toNat + n.toNat = (c.acctOrEmpty coins).splAmount.toNat ∧
      (∀ k' a, k' ≠ seller → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  have S := h.setup progId
  obtain ⟨post, run⟩ := sell_runs (progId := progId) h g sh coin
  have coin' : Coin c k := by unfold Coin; rw [h.itsMint]; exact coin
  obtain ⟨t, sel, va, co, st, sh', e0, e3, e4, pay, less, rest⟩ := sell_of_run S.bounds h.once (by rw [h.size]; decide) h.opcode run
    (fun k' _ a ha => h.live k' a ha) g rfl sh coin' rfl
  cases e0; cases e3; cases e4
  rw [h.amount] at st less
  have runs : executeChainTxn c progId entrypoint (saleAccounts seller k mint vault coins) signers ix =
      commitTx c (saleAccounts seller k mint vault coins) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (saleAccounts seller k mint vault coins) signers ix progId) = .ok () post := run
    simp only [run']
  have cap := h.cap sh coin
  obtain ⟨paid, t', st', sol⟩ := rules_accept g h.pos h.whole cap
  rw [st] at st'
  cases st'
  refine ⟨_, t, runs, ?_, st, good_step g st, sh', ?_, less, rest⟩
  · intro same
    rw [same] at less
    have := h.pos
    omega
  · have pay : ((commitTx c (saleAccounts seller k mint vault coins) signers post).acctOrEmpty seller).lamports.toNat + t.sol =
      (c.acctOrEmpty seller).lamports.toNat + s.sol := pay
    omega
end

/-- The instruction data that the client builds: the number 2, then the two amounts, lowest byte first. -/
def saleData (n min : UInt64) : ByteArray := ⟨((2 : UInt8) :: (u64ToLeBytes n ++ u64ToLeBytes min)).toArray⟩

/-- Eight bytes written lowest first are read back as the same number. -/
theorem read_back {d : ByteArray} {o : Nat} {w : UInt64} (fit : o + 8 ≤ d.size) (small : d.size < 2 ^ 32)
    (h : ∀ i, i < 8 → byteArrayRead d (o + i) = (u64ToLeBytes w)[i]?.getD 0) : byteArrayReadU64 d o = w := by
  let m : SvmState := (serializeTx { accts := fun _ => none } [] [] d Pubkey.zero)
  let m' : SvmState := { m with mem := fun p => byteArrayRead d p.toNat }
  have e : m'.readU64 (0 + UInt64.ofNat o) = byteArrayReadU64 d o := by
    refine word_of_bytes fit (by change 0 + o + 8 ≤ _; omega) fun i hi => ?_
    have z : (0 : UInt64) + UInt64.ofNat i = UInt64.ofNat i := UInt64.zero_add _
    change byteArrayRead d (0 + UInt64.ofNat i).toNat = _
    rw [z, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [← e, UInt64.zero_add]
  apply u64ToLeBytes_injective
  have r : u64ToLeBytes (m'.readU64 (UInt64.ofNat o)) = memReadBytes m'.mem (UInt64.ofNat o) 8 :=
    (memReadBytes_8_eq_u64ToLeBytes m'.mem (UInt64.ofNat o)).symm
  have at_ (i : Nat) (hi : i < 8) : m'.mem (UInt64.ofNat o + UInt64.ofNat i) = (u64ToLeBytes w)[i]?.getD 0 := by
    rw [← h i hi]
    change byteArrayRead d (UInt64.ofNat o + UInt64.ofNat i).toNat = _
    rw [← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [r]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 8
  · have := at_ i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp [memReadBytes, u64ToLeBytes, UInt64.add_assoc] at this ⊢; exact this
  · rw [List.getElem?_eq_none (by simp [memReadBytes]; omega), List.getElem?_eq_none (by simp [u64ToLeBytes]; omega)]

/-- For every two amounts, the client's data is what `HonestSale` asks for. -/
theorem saleData_ok (n min : UInt64) : (saleData n min).size = 17 ∧ byteArrayRead (saleData n min) 0 = 2 ∧
    byteArrayReadU64 (saleData n min) 1 = n ∧ byteArrayReadU64 (saleData n min) 9 = min := by
  refine ⟨rfl, rfl, read_back (show 1 + 8 ≤ 17 by decide) (show 17 < 2 ^ 32 by decide) ?_,
    read_back (show 9 + 8 ≤ 17 by decide) (show 17 < 2 ^ 32 by decide) ?_⟩ <;>
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

end Promises.Whole
