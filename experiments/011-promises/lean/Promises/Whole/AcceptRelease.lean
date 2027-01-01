/- Instruction 7, the other direction: the creator gets every waiting coin that the dates have set free, whenever they ask. -/
import Promises.Whole.Release
import Promises.Whole.Held
import Promises.Whole.AcceptBuy
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.MathSpecs (StackRoom)
open LeanSVM.Verify.ConstructivePdaTransferAuto (pdaTransferInputs)
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-- `mayTake` answers for every amount that the rules set free. -/
theorem mayTake_answers {cliff stop held taken coins now : UInt64} {s : SvmState} {k : Choices} (room : StackRoom s 8)
    (hc : cliff.toNat = k.cliff) (hs : stop.toNat = k.stop) (d : k.cliff ≤ k.stop) (pos : 0 < coins.toNat)
    (due : taken.toNat + coins.toNat ≤ free k held.toNat now.toNat) : ∃ q, mayTake cliff stop held taken coins now s = .ok q s := by
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have most := free_le k held.toNat now.toNat
  have top := held.toNat_lt
  have late : k.cliff ≤ now.toNat := Nat.le_of_not_lt fun n => by unfold free at due; rw [ite_eq_left n] at due; omega
  let whole := if cliff < stop then stop - cliff else 1
  have wn : 0 < whole.toNat := by
    change 0 < (if cliff < stop then stop - cliff else 1).toNat
    split
    · rename_i lt
      have := UInt64.lt_iff_toNat_lt.mp lt
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega
    · omega
  let passed := if now < stop then now - cliff else whole
  have q : MathSpecs.floorMulDiv held.toNat passed.toNat whole.toNat = free k held.toNat now.toNat := by
    unfold free MathSpecs.floorMulDiv
    rw [ite_eq_right (by omega)]
    change held.toNat * (if now < stop then now - cliff else whole).toNat / whole.toNat = _
    by_cases early : now < stop
    · have early' := UInt64.lt_iff_toNat_lt.mp early
      have lt : cliff < stop := UInt64.lt_iff_toNat_lt.mpr (by omega)
      rw [ite_eq_left early, ite_eq_right (show ¬ k.stop ≤ now.toNat by omega), show whole = stop - cliff from ite_eq_left lt,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hc, hs]
    · have late' := mt UInt64.lt_iff_toNat_lt.mpr early
      rw [ite_eq_right early, ite_eq_left (show k.stop ≤ now.toNat by omega)]
      exact Nat.mul_div_cancel _ wn
  obtain ⟨f, m, hf, val, _⟩ := TxForward.fwd_mulDiv64 held passed whole s (fun z => by rw [z] at wn; omega) (by rw [q]; omega) room
  have same : m = s := ((Math.mulDiv64_ok_iff ..).mp hf.run).2.2
  subst same
  have sum : taken.toNat + coins.toNat < 2 ^ 64 := by omega
  refine ⟨taken + coins, ?_⟩
  unfold mayTake
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega)))) ?_
  refine andThen hf.run ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr pos))) ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ sum).run ?_
  exact andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap sum, val, q]; exact due)))) rfl

/-- The accounts of a release, in the order the client sends them. `w`: may the transaction write the creator's account? (It may
when the creator pays the network's fee.) -/
def releaseAccounts (w : Bool) (creator curve authority mint vault coins : Pubkey) : List TxAccMeta :=
  [⟨creator, w⟩, ⟨curve, true⟩, ⟨authority, false⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨coins, true⟩, ⟨splTokenProgId, false⟩]

/-- An honest request for `n` of the waiting coins of the curve at `k` that shows `s`. -/
structure HonestRelease (c : Chain) (progId k authority mint vault creator coins : Pubkey) (w : Bool) (signers : List Pubkey) (ix : ByteArray)
    (n : UInt64) (bump : UInt8) (s : State) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ releaseAccounts w creator k authority mint vault coins, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the seven accounts are seven different accounts -/
  once : ((releaseAccounts w creator k authority mint vault coins).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the creator that the curve account names signed -/
  itsCreator : byteArrayReadPubkey (c.acctOrEmpty k).data 72 = creator
  signed : creator ∈ signers
  /-- the instruction data is 9 bytes: the number 7 and the amount -/
  size : ix.size = 9
  opcode : byteArrayRead ix 0 = 7
  amount : byteArrayReadU64 ix 1 = n
  /-- at least the smallest part of a coin, and no more than the dates have set free by now and is not taken yet -/
  pos : 0 < n.toNat
  due : s.taken + n.toNat ≤ free s.cfg s.held c.unixTimestamp.toNat
  /-- the network's clock shows a date (a number of seconds that is not negative) -/
  date : c.unixTimestamp ≤ maxDate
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

section
variable {c : Chain} {progId k authority mint vault creator coins : Pubkey} {w : Bool} {signers : List Pubkey} {ix : ByteArray} {n : UInt64}
  {bump : UInt8} {s : State}

theorem HonestRelease.setup (h : HonestRelease c progId k authority mint vault creator coins w signers ix n bump s) :
    LocalTxSetup c (releaseAccounts w creator k authority mint vault coins) signers ix progId :=
  ⟨h.sizes, show 7 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

/-- The program runs to its end. -/
theorem release_runs (h : HonestRelease c progId k authority mint vault creator coins w signers ix n bump s) {rent : Nat} (g : Good s)
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) :
    ∃ post, entrypoint ACC_MEM_LO h.setup.slots.sPre = .ok () post := by
  generalize hS : h.setup = S
  clear hS
  obtain ⟨V, ⟨uV, hV, stV, exV⟩, ownV, deV⟩ := h.vaultOk
  obtain ⟨H, uH, hH, stH, exH⟩ := h.coinsOk
  obtain ⟨A, hA, oA, zA, bA, _, _, _, _, _, v, hv, zv, av⟩ := sh.curve
  have kA := acctOrEmpty_eq hA
  have itsMint := h.itsMint
  have itsVault := h.itsVault
  have itsBump := h.itsBump
  have itsCreator := h.itsCreator
  rw [kA] at itsMint itsVault itsBump itsCreator
  rw [itsVault, uV] at hv
  injection hv with hv
  subst hv
  have L {i : Nat} (hi : i < 7) : i < (releaseAccounts w creator k authority mint vault coins).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have f2 := S.facts 2 (L (by decide))
  have f3 := S.facts 3 (L (by decide))
  have f4 := S.facts 4 (L (by decide))
  have f5 := S.facts 5 (L (by decide))
  have f6 := S.facts 6 (L (by decide))
  have e1 : S.slots.acct ⟨1, L (by decide)⟩ = A := (S.acct_eq ⟨1, L (by decide)⟩ k).trans kA
  have e3 : S.slots.acct ⟨3, L (by decide)⟩ = c.acctOrEmpty mint := S.acct_eq ⟨3, L (by decide)⟩ mint
  have e4 : S.slots.acct ⟨4, L (by decide)⟩ = V := (S.acct_eq ⟨4, L (by decide)⟩ vault).trans (acctOrEmpty_eq uV)
  have e5 : S.slots.acct ⟨5, L (by decide)⟩ = H := (S.acct_eq ⟨5, L (by decide)⟩ coins).trans (acctOrEmpty_eq uH)
  have hSU : SUPPLY = 1000000000000000 := rfl
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  have M := sh.more _ hA
  have r8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : m.readU64 (p 1 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    rw [dataW]; exact (f1.readU64 o (by rw [e1, zA]; exact fit)).trans (by rw [e1])
  have vaultHas : n.toNat ≤ s.vault := by
    have := g.coins
    have := g.vTokLow
    have := gap_le_min s.cfg.graduates s.pool
    have := free_le s.cfg s.held c.unixTimestamp.toNat
    have := h.due
    omega
  have neV : vault ≠ coins := by
    have := h.once
    simp only [releaseAccounts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or] at this
    exact this.2.2.2.2.1.1
  have capV := coin.cap vault coins V H neV uV uH hV hH
  have z1 : m.readU64 (p 1 + ABI.accDataLenOffset) = 216 := f1.dataLen.trans (by rw [e1, zA]; rfl)
  have order {i j : Nat} (hj : j < 7) (hij : i < j) := slot_order S.bounds S.slots (fun _ => rfl) (i := i) (j := j) hij (L hj)
  have o12 : (p 1).toNat + 88 + (S.slots.acct ⟨1, L (by decide)⟩).data.size + 10240 ≤ (p 2).toNat := order (j := 2) (by decide) (by decide)
  have o23 : (p 2).toNat + 88 + (S.slots.acct ⟨2, L (by decide)⟩).data.size + 10240 ≤ (p 3).toNat := order (j := 3) (by decide) (by decide)
  have o34 : (p 3).toNat + 88 + (S.slots.acct ⟨3, L (by decide)⟩).data.size + 10240 ≤ (p 4).toNat := order (j := 4) (by decide) (by decide)
  have o45 : (p 4).toNat + 88 + (S.slots.acct ⟨4, L (by decide)⟩).data.size + 10240 ≤ (p 5).toNat := order (j := 5) (by decide) (by decide)
  have o56 : (p 5).toNat + 88 + (S.slots.acct ⟨5, L (by decide)⟩).data.size + 10240 ≤ (p 6).toNat := order (j := 6) (by decide) (by decide)
  have lo1 : ACC_MEM_LO.toNat ≤ (p 1).toNat := f1.above
  have h6 : (p 6).toNat + 88 + (S.slots.acct ⟨6, L (by decide)⟩).data.size + 10240 < 2 ^ 64 := f6.fits
  have hi6 : (p 6).toNat + 88 < 2 ^ 64 := by omega
  clear h6
  rw [e1, zA] at o12
  -- the time
  obtain ⟨t, hn⟩ := readNow_answers (s := m) ⟨by change _ < STACK_MEM_HI.toNat; decide, Nat.le_refl _, by change STACK_MEM_HI.toNat % 8 = 0; decide⟩ h.date
  obtain ⟨_, _, _, sm⟩ := readNow_is hn (by change _ < STACK_MEM_HI.toNat; decide) (Nat.le_refl _)
  have asked := readNow_asks hn (by change _ < STACK_MEM_HI.toNat; decide)
  obtain ⟨link, budget, base⟩ := readNow_quiet hn
  have sp : t.stackSp.toNat + 40 = STACK_MEM_HI.toNat := asked.sp
  have eHi : STACK_MEM_HI.toNat = 8590196728 := rfl
  have at1 (o : UInt64) (fit : o.toNat ≤ 216) : (p 1 + (ABI.accDataOffset + o)).toNat = (p 1).toNat + 88 + o.toNat := by
    have e : (ABI.accDataOffset + o).toNat = 88 + o.toNat := u64_add_toNat_noWrap (a := ABI.accDataOffset) (by change 88 + _ < _; omega)
    rw [u64_add_toNat_noWrap (by omega), e]; omega
  have t8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : t.readU64 (p 1 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    have := at1 o (by omega)
    rw [← r8 o fit]; exact word_same (by omega) fun x _ _ => sm x (by omega)
  have t1 : t.readU8 (p 1 + (ABI.accDataOffset + 1)) = bump := by
    have := at1 1 (by decide)
    refine (sm _ (by omega)).trans ?_
    change m.readU8 (p 1 + (ABI.accDataOffset + 1)) = bump
    rw [dataW]; exact (f1.readU8 1 (by rw [e1, zA]; decide)).trans (by rw [e1]; exact itsBump)
  have room8 : StackRoom t 8 := ⟨by omega, by omega⟩
  obtain ⟨q, hq⟩ := mayTake_answers (now := c.unixTimestamp) (coins := n) (k := s.cfg) room8
    ((congrArg UInt64.toNat (t8 oCliff (by decide))).trans M.cliff) ((congrArg UInt64.toNat (t8 oStop (by decide))).trans M.stop) g.ok.dates h.pos
    (held := t.readU64 (p 1 + (ABI.accDataOffset + oHeld))) (taken := t.readU64 (p 1 + (ABI.accDataOffset + oTaken)))
    (by rw [show (t.readU64 (p 1 + (ABI.accDataOffset + oHeld))).toNat = s.held from (congrArg UInt64.toNat (t8 oHeld (by decide))).trans M.held,
          show (t.readU64 (p 1 + (ABI.accDataOffset + oTaken))).toNat = s.taken from (congrArg UInt64.toNat (t8 oTaken (by decide))).trans M.taken]
        exact h.due)
  -- the coins from the vault to the creator
  have input := pdaTransferInputs S (tok := ⟨6, L (by decide)⟩) (src := ⟨4, L (by decide)⟩) (mint := ⟨3, L (by decide)⟩)
    (dst := ⟨5, L (by decide)⟩) (auth := ⟨2, L (by decide)⟩) (amount := n) (decimals := 6) (by simp)
    (S.metaWritable ⟨4, L (by decide)⟩ rfl) (S.metaWritable ⟨5, L (by decide)⟩ rfl)
    (by
      rw [e4, e5]
      exact ⟨hV.1, h.mintOwner, hH.1, hV.2.1, h.mintSize, hH.2.1, h.mintInit, h.mintDecimals, stV, stH, hV.2.2, hH.2.2,
        coin.plain _ _ uV hV, coin.plain _ _ uH hH, ownV, Or.inl (by rw [deV]; decide), by rw [av]; exact vaultHas,
        by omega, exV, exH⟩)
  have lo2 : ACC_MEM_LO.toNat ≤ (p 2).toNat := by omega
  have input' := inputs_kept (t := t) input asked.hand asked.rights link asked.slots (by rw [budget]; exact (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide))
    (base.trans rfl) (fun x hx => sm x (by have : (p 6).toNat ≤ x.toNat := hx.1; omega)) (fun x hx => sm x (by have : (p 4).toNat ≤ x.toNat := hx.1; omega))
    (fun x hx => sm x (by have : (p 3).toNat ≤ x.toNat := hx.1; omega)) (fun x hx => sm x (by have : (p 5).toNat ≤ x.toNat := hx.1; omega))
    (fun x hx => sm x (by have : (p 2).toNat ≤ x.toNat := hx.1; omega))
  have keyAt (i : Nat) (hi : (p i).toNat + 88 < 2 ^ 64) : (AccountView.keyPtr (p i)).toNat = (p i).toNat + 8 := keyPtr_toNat_of_lt (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have k1 := keyAt 1 (by omega)
  have k2 := keyAt 2 (by omega)
  have seedIs : readPubkey t (AccountView.keyPtr (p 1)) = k :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => sm x (by have := hx.1; omega)).trans f1.key
  have authIs : readPubkey t (AccountView.keyPtr (p 2)) = authority :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => sm x (by have := hx.1; omega)).trans f2.key
  have caller : t.callerProgramId = pubkeyToBytes progId := asked.prog
  obtain ⟨u, hu, _⟩ := tokenTransferCheckedSigned_exec_ok_general input' (tag := tag) (seed := AccountView.keyPtr (p 1)) (bump := bump)
    ⟨by omega, by omega⟩ f1.keySpan (by rw [caller]; exact rfl)
    (by rw [seedIs, caller, show accKey t (S.slots.slotPtr 2) = authority from authIs]; exact h.derived)
    (by rw [show accKey t (S.slots.slotPtr 2) = authority from authIs]; exact h.offCurve)
  refine ⟨u.writeU64 (p 1 + (ABI.accDataOffset + oTaken)) q, ?_⟩
  have len9 : (TxBuilderAuto.ixSlice S.slots).len = 9 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have P : ACC_MEM_LO.toNat ≤ (TxBuilderAuto.ixSlice S.slots).ptr.toNat ∧ (TxBuilderAuto.ixSlice S.slots).ptr.toNat + ix.size + 32 < 2 ^ 64 := ix_ptr S.bounds
  have i1 : t.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = n := by
    have a : ((TxBuilderAuto.ixSlice S.slots).ptr + 1).toNat = (TxBuilderAuto.ixSlice S.slots).ptr.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by change _ + 1 < _; omega)
    exact (word_same (by omega) fun x _ _ => sm x (by omega)).trans ((S.ixWord 1 (by rw [h.size]; decide)).trans h.amount)
  have next (i : Nat) (hi : i < 7) := S.slots.nextCursor_at (i := i) (L hi)
  have tagNo (w : UInt8) := S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (w := w)
  have tag7 := S.ixTag 0 (by rw [h.size]; decide) h.opcode
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len9]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_right (tagNo 0 (by decide)), ite_eq_right (tagNo 1 (by decide)), ite_eq_right (tagNo 2 (by decide)), ite_eq_right (tagNo 3 (by decide)),
    ite_eq_right (tagNo 4 (by decide)), ite_eq_right (tagNo 5 (by decide)), ite_eq_right (tagNo 6 (by decide)), ite_eq_left tag7]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold release
  refine andThen (require_succeeds _ _ _ (by rw [len9]; decide)) ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (next 2 (by decide)) ?_
  refine andThen (next 3 (by decide)) ?_
  refine andThen (next 4 (by decide)) ?_
  refine andThen (next 5 (by decide)) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.signer_ne h.signed))) ?_
  refine andThen (requireCurve_ok f1.marker (f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl))
    (f1.owned (by rw [e1]; exact oA)) z1
    (by rw [dataW]; exact (f1.readU8 0 (by rw [e1, zA]; decide)).trans (by rw [e1]; exact bA))) ?_
  refine andThen (requireKept_ok f0.marker ((f1.readPubkey oCreator (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsCreator : _ = creator).trans f0.key.symm))) ?_
  refine andThen (requireKept_ok f3.marker ((f1.readPubkey oMint (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsMint : _ = mint).trans f3.key.symm))) ?_
  refine andThen (requireKept_ok f4.marker ((f1.readPubkey oVault (by rw [e1, zA]; decide)).trans
    ((by rw [e1]; exact itsVault : _ = vault).trans f4.key.symm))) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f2.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f5.marker, rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f6.marker, rfl⟩) ?_
  refine andThen (TxForward.fwd_checkTokenProg _ _ f6.key).run ?_
  refine andThen hn ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oCliff))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oStop))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oHeld))) (t := t) rfl ?_
  refine andThen (a := t.readU64 (p 1 + (ABI.accDataOffset + oTaken))) (t := t) rfl ?_
  refine andThen (a := n) (t := t) (congrArg (fun x => SvmStep.ok x t) i1) ?_
  refine andThen hq ?_
  refine andThen (a := bump) (t := t) (congrArg (fun x => SvmStep.ok x t) t1) ?_
  refine andThen hu ?_
  rfl

/-- **Every honest release is accepted.** If the curve at `k` shows a good state and the creator asks for `n` of the waiting
coins that the dates have set free, the network runs the program to its end, the chain really changes, and after it: the curve
shows the next state of the rules, the receiving account has exactly `n` coins more, and every account other than the
creator's, the curve, the vault and that one is as it was. (`coin` is what the token program keeps true of the coin; see
`CoinFacts`. The network's own fee for the transaction is outside this model.) -/
theorem release_accepted (h : HonestRelease c progId k authority mint vault creator coins w signers ix n bump s) {rent : Nat} (g : Good s)
    (sh : Shows c progId k rent s) (coin : CoinFacts c mint) :
    ∃ c' t, executeChainTxn c progId entrypoint (releaseAccounts w creator k authority mint vault coins) signers ix = c' ∧ c' ≠ c ∧
      step s (.release c.unixTimestamp.toNat n.toNat) = some t ∧ t.taken = s.taken + n.toNat ∧ Good t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty coins).splAmount.toNat = (c.acctOrEmpty coins).splAmount.toNat + n.toNat ∧
      (∀ k' a, k' ≠ creator → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k μ) := by
  have S := h.setup
  obtain ⟨post, run⟩ := release_runs h g sh coin
  have coin' : Coin c k := by unfold Coin; rw [h.itsMint]; exact coin
  obtain ⟨t, va, co, st, sh', _, e4, e5, more, rest, notes⟩ := release_of_run S.bounds h.once (by rw [h.size]; decide) h.opcode run rfl
    (fun k' _ a ha => h.live k' a ha) g rfl sh coin'
  cases e4; cases e5
  rw [h.amount] at st more
  rw [h.itsCreator] at rest
  have runs : executeChainTxn c progId entrypoint (releaseAccounts w creator k authority mint vault coins) signers ix =
      commitTx c (releaseAccounts w creator k authority mint vault coins) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (releaseAccounts w creator k authority mint vault coins) signers ix progId) = .ok () post := run
    simp only [run']
  refine ⟨_, t, runs, ?_, st, (release_moves_only_held st).2.2.2.2.2.2, good_step g st, sh', more, rest, notes⟩
  intro same
  rw [same] at more
  have := h.pos
  omega
end

/-- The instruction data that the client builds: the number 7, then the amount, lowest byte first. -/
def releaseData (n : UInt64) : ByteArray := ⟨((7 : UInt8) :: u64ToLeBytes n).toArray⟩

/-- For every amount, the client's data is what `HonestRelease` asks for. -/
theorem releaseData_ok (n : UInt64) : (releaseData n).size = 9 ∧ byteArrayRead (releaseData n) 0 = 7 ∧ byteArrayReadU64 (releaseData n) 1 = n := by
  refine ⟨rfl, rfl, read_back (show 1 + 8 ≤ 9 by decide) (show 9 < 2 ^ 32 by decide) ?_⟩
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
end Promises.Whole
