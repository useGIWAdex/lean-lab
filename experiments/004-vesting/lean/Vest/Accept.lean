/-
  Instruction 1, the other direction: the program accepts every honest withdrawal.

  `Share.lean` says what an accepted withdrawal does. This file says that an honest one is accepted: if the owner signs
  and asks for no more than what has come free and was not taken yet, the program runs to its end, its call to the token
  program included, and the receiver gets exactly those coins.
-/
import Vest.Share
import Vest.Start
import LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveAuto
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
namespace Vest
open Vest.Program
set_option maxHeartbeats 2000000

/-- One step that succeeds, and then the rest. -/
theorem andThen {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t u : SvmState} {a : α} {r : β}
    (h : m s = .ok a t) (next : f a t = .ok r u) : (m >>= f) s = .ok r u := (bind_ok_iff ..).mpr ⟨a, t, h, next⟩

/-- The accounts of a withdrawal, in the order the client sends them; `true` = the transaction may write it. -/
def withdrawAccounts (k owner mint vault to authority : Pubkey) : List TxAccMeta :=
  [⟨k, true⟩, ⟨owner, false⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨to, true⟩, ⟨authority, false⟩, ⟨splTokenProgId, false⟩]

/-- `k` is an ordinary, usable account of the token program for the coin `mint`: it exists, it is not frozen, it is not
wrapped SOL, and it is not a program. -/
structure Usable (c : Chain) (mint k : Pubkey) (a : ChainAcct) : Prop where
  here : c.accts k = some a
  owner : a.owner = splTokenProgId
  size : a.data.size = 165
  mint : a.splMint = mint
  /-- initialized and not frozen -/
  state : a.splState = 1
  plain : a.splIsNative = 0
  data : a.executable = false

/-- An honest withdrawal of `n` coins from the vesting account at `k` that says `B`. -/
structure HonestWithdrawal (c : Chain) (progId k mint to authority : Pubkey) (B : Book) (bump : UInt8) (signers : List Pubkey) (ix : ByteArray)
    (n : UInt64) (v r : ChainAcct) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ withdrawAccounts k B.owner mint B.vault to authority, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the seven accounts are seven different accounts -/
  once : ((withdrawAccounts k B.owner mint B.vault to authority).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the owner signed -/
  signed : B.owner ∈ signers
  /-- the instruction data is 9 bytes: the number 1 and the amount of coins -/
  size : ix.size = 9
  opcode : byteArrayRead ix 0 = 1
  amount : byteArrayReadU64 ix 1 = n
  /-- something is taken -/
  pos : 0 < n.toNat
  /-- the dates are in order, and the first one has come -/
  real : B.start.toNat < B.stop.toNat
  late : B.start.toNat ≤ c.unixTimestamp.toNat
  /-- the network's clock shows a date: it is a signed number and not negative -/
  clock : c.unixTimestamp ≤ maxDate
  /-- no more than what has come free by now, less what was taken before -/
  free : B.taken.toNat + n.toNat ≤ B.free c.unixTimestamp
  /-- the coin is the one written in the vesting account: an initialized mint of the token program -/
  itsMint : byteArrayReadPubkey (c.acctOrEmpty k).data 8 = mint
  mintOwner : (c.acctOrEmpty mint).owner = splTokenProgId
  mintSize : (c.acctOrEmpty mint).data.size = 82
  mintInit : byteArrayRead (c.acctOrEmpty mint).data 45 = 1
  /-- the vault is usable: nobody has frozen it -/
  vaultOk : Usable c mint B.vault v
  /-- the receiver's account of the coin is usable too, and has room for the coins -/
  toOk : Usable c mint to r
  room : r.splAmount.toNat + n.toNat < 2 ^ 64
  /-- the vault's authority is the address derived from "vest", the vesting account and the bump written in it (`create`
  checks it), and it is not on the curve, so that nobody can have a key for it -/
  itsBump : byteArrayRead (c.acctOrEmpty k).data 1 = bump
  derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority
  offCurve : ConcreteIsOffCurvePda authority

/-- The clock answers, and nothing above the stack changes. -/
theorem readNow_ok {s : SvmState} (sp : s.stackSp = STACK_MEM_HI) (date : s.unixTimestamp ≤ maxDate) :
    ∃ t, readNow s = .ok s.unixTimestamp t ∧ PlainStep s t ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 40 := by
  obtain ⟨p, hp⟩ : ∃ p : UInt64, p = STACK_MEM_HI - 40 := ⟨_, rfl⟩
  have at_ : p.toNat = STACK_MEM_HI.toNat - 40 := by rw [hp]; decide
  rw [← hp]
  let s1 : SvmState := { s with stackSp := p }
  obtain ⟨rc, t, run, rc0, sp', _, _, _, _, now⟩ := TxForward.fwd_getClock p s1 (by rw [hp]; decide) (by rw [at_]; decide) (by rw [at_]; decide)
  subst rc0
  have all : readNow s = .ok s.unixTimestamp t := by
    unfold readNow
    refine andThen (a := p) (t := s1) ?_ ?_
    · exact (stackAlloc_ok_iff ..).mpr ⟨by rw [sp, hp]; decide, rfl⟩
    refine andThen run.run ?_
    refine andThen (require_succeeds _ _ _ rfl) ?_
    refine andThen (a := s.unixTimestamp) (t := t) (congrArg (fun x => SvmStep.ok x t) now) ?_
    exact andThen (require_succeeds _ _ _ (decide_eq_true date)) rfl
  refine ⟨t, all, ?_, run.mem, sp'⟩
  have h := run.run
  unfold getClock sysGetClock at h
  repeat' split at h
  all_goals
    cases h
    try exact ⟨_, _, rfl⟩

/-- The program's arithmetic lets an honest amount through. -/
theorem mayTake_ok {start stop total taken amount now : UInt64} {s : SvmState} (sp : 8 ≤ s.stackSp.toNat) (sp' : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (real : start.toNat < stop.toNat) (late : start.toNat ≤ now.toNat) (pos : 0 < amount.toNat)
    (free : taken.toNat + amount.toNat ≤ Rules.unlocked start.toNat stop.toNat total.toNat now.toNat) :
    mayTake start stop total taken amount now s = .ok (taken + amount) s := by
  have m : (if now < stop then now else stop).toNat = min now.toNat stop.toNat := by
    split <;> rename_i h
    · have := UInt64.lt_iff_toNat_lt.mp h; omega
    · have := mt UInt64.lt_iff_toNat_lt.mpr h; omega
  have small := total.toNat_lt
  have top : Rules.unlocked start.toNat stop.toNat total.toNat now.toNat ≤ total.toNat := Rules.never_more_than_total
  have h1 : start.toNat ≤ (if now < stop then now else stop).toNat := by rw [m]; omega
  have d1 : ((if now < stop then now else stop) - start).toNat = min now.toNat stop.toNat - start.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1), m]
  have d2 : (stop - start).toNat = stop.toNat - start.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have val : floorMulDiv total.toNat ((if now < stop then now else stop) - start).toNat (stop - start).toNat =
      Rules.unlocked start.toNat stop.toNat total.toNat now.toNat := by rw [d1, d2]; rfl
  obtain ⟨q, t, hq, hv, _⟩ := mulDiv64_succeeds_full total ((if now < stop then now else stop) - start) (stop - start) s
    (fun e => by have := congrArg UInt64.toNat e; rw [d2] at this; change _ = 0 at this; omega) (by rw [val]; omega) ⟨sp, sp'⟩
  have same := ((Math.mulDiv64_ok_iff ..).mp hq).2.2
  subst same
  have add : (taken + amount).toNat = taken.toNat + amount.toNat := u64_add_toNat_noWrap (by omega)
  unfold mayTake
  refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ h1).run ?_
  refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ (by omega)).run ?_
  refine andThen hq ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr pos))) ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ (by omega)).run ?_
  exact andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [add, hv, val]; exact free)))) rfl

theorem requireVest_ok {m : SvmState} {v progId : Ptr} (h0 : m.mem v = ABI.nonDupMarker)
    (h2 : readPubkey m (AccountView.ownerPtr v) = readPubkey m progId)
    (h3 : m.readU64 (v + ABI.accDataLenOffset) = 136) (h4 : m.readU8 (v + (ABI.accDataOffset + 0)) = 1) :
    requireVest v progId m = .ok () m := by
  unfold requireVest
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h0, rfl⟩) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ h2).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr h3)) ?_
  refine andThen (a := m.readU8 (v + (ABI.accDataOffset + 0))) (t := m) rfl ?_
  exact require_succeeds _ _ _ (beq_iff_eq.mpr h4)

theorem requireKept_ok {m : SvmState} {v acc : Ptr} {off : UInt64} (h0 : m.mem acc = ABI.nonDupMarker)
    (h1 : readPubkey m (AccountView.dataPtr v + off) = readPubkey m (AccountView.keyPtr acc)) :
    requireKept v acc off m = .ok () m := by
  unfold requireKept
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h0, rfl⟩) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ h1).run ?_
  exact require_succeeds _ _ _ rfl

theorem requireTokenOwned_ok {m : SvmState} {acc : Ptr} (h : readPubkey m (AccountView.ownerPtr acc) = splTokenProgId) :
    requireTokenOwned acc m = .ok () m := by
  unfold readPubkey splTokenProgId at h
  injection h with a b c d
  have a' : m.readU64 (AccountView.ownerPtr acc + 0) = TOKEN_PROG_W0 := by rw [UInt64.add_zero]; exact a
  unfold requireTokenOwned
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 0)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 8)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 16)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (AccountView.ownerPtr acc + 24)) (t := m) rfl ?_
  refine require_succeeds _ _ _ ?_
  rw [a', b, c, d]; decide

section
variable {c : Chain} {progId k mint to authority : Pubkey} {B : Book} {bump : UInt8} {signers : List Pubkey} {ix : ByteArray} {n : UInt64}
  {v r : ChainAcct}

theorem HonestWithdrawal.setup (h : HonestWithdrawal c progId k mint to authority B bump signers ix n v r) :
    LocalTxSetup c (withdrawAccounts k B.owner mint B.vault to authority) signers ix progId :=
  ⟨h.sizes, show 7 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

/-- The program runs to its end. -/
theorem withdraw_runs (L : Vesting c progId k B authority v) (h : HonestWithdrawal c progId k mint to authority B bump signers ix n v r) :
    ∃ post, withdraw (h.setup.slots.slotPtr 0) h.setup.slots.progIdPtr (TxBuilderAuto.ixSlice h.setup.slots).ptr
        (TxBuilderAuto.ixSlice h.setup.slots).len h.setup.slots.sPre = .ok () post ∧
      entrypoint ACC_MEM_LO h.setup.slots.sPre = .ok () post := by
  generalize h.setup = S
  obtain ⟨A, hA, oA, zA, bA, vA, wA, a104, a112, a120, a128⟩ := L.book
  have kA := acctOrEmpty_eq hA
  have itsMint := h.itsMint
  have itsBump := h.itsBump
  rw [kA] at itsMint itsBump
  have V := h.vaultOk
  have R := h.toOk
  have Li {i : Nat} (hi : i < 7) : i < (withdrawAccounts k B.owner mint B.vault to authority).length := hi
  have f0 := S.facts 0 (Li (by decide))
  have f1 := S.facts 1 (Li (by decide))
  have f2 := S.facts 2 (Li (by decide))
  have f3 := S.facts 3 (Li (by decide))
  have f4 := S.facts 4 (Li (by decide))
  have f5 := S.facts 5 (Li (by decide))
  have f6 := S.facts 6 (Li (by decide))
  have e0 : S.slots.acct ⟨0, Li (by decide)⟩ = A := (S.acct_eq ⟨0, Li (by decide)⟩ k).trans kA
  have e3 : S.slots.acct ⟨3, Li (by decide)⟩ = v := (S.acct_eq ⟨3, Li (by decide)⟩ B.vault).trans (acctOrEmpty_eq V.here)
  have e4 : S.slots.acct ⟨4, Li (by decide)⟩ = r := (S.acct_eq ⟨4, Li (by decide)⟩ to).trans (acctOrEmpty_eq R.here)
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨t, clock, plain, stack, sp⟩ := readNow_ok (s := m) rfl h.clock
  have same := stackOnly_iff.mp stack
  have tsp : t.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by rw [sp]; decide
  -- the words of the vesting account, read after the clock
  have fit0 := f0.fits
  have abv0 := f0.above
  have w (o : UInt64) (ho : o.toNat + 8 ≤ 136) : t.readU64 (p 0 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    rw [dataW]
    have span : inAccMem (p 0) (88 + 136) := ⟨abv0, by rw [e0, zA] at fit0; change (S.slots.slotPtr 0).toNat + _ < _; omega⟩
    rw [stackOnly_preserves_readU64 stack (inAccMem_data_field span ho)]
    exact (f0.readU64 o (by rw [e0, zA]; exact ho)).trans (by rw [e0])
  have q1 := (w oStart (by decide)).trans a104
  have q2 := (w oEnd (by decide)).trans a112
  have q3 := (w oTotal (by decide)).trans a120
  have q4 := (w oTaken (by decide)).trans a128
  have P := ix_ptr S.bounds
  have len9 : (TxBuilderAuto.ixSlice S.slots).len = 9 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have i1 : t.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = n := by
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have z := h.size
    have at1 : ((TxBuilderAuto.ixSlice S.slots).ptr + 1).toNat = (TxBuilderAuto.ixSlice S.slots).ptr.toNat + 1 :=
      u64_add_toNat_noWrap (by change (afterAccsPtr ACC_MEM_LO (txAccSpecs c _ signers) + 8).toNat + _ < _; omega)
    rw [stackOnly_preserves_readU64 stack ⟨by rw [at1]; change _ ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c _ signers) + 8).toNat + _; omega,
      by rw [at1]; change (afterAccsPtr ACC_MEM_LO (txAccSpecs c _ signers) + 8).toNat + _ + _ < _; omega⟩]
    exact (S.ixWord 1 (by rw [h.size]; decide)).trans h.amount
  have free := h.free
  have most : B.free c.unixTimestamp ≤ B.total.toNat := Rules.never_more_than_total
  have backed := L.backed
  have rule : mayTake B.start B.stop B.total B.taken n c.unixTimestamp t = .ok (B.taken + n) t :=
    mayTake_ok (by rw [tsp]; decide) (by rw [tsp]; omega) h.real h.late h.pos h.free
  -- the call to the token program
  let dec := byteArrayRead (c.acctOrEmpty mint).data 44
  have size2 : (S.slots.acct ⟨2, Li (by decide)⟩).data.size = 82 := h.mintSize
  have d1 : t.readU8 (AccountView.dataPtr (p 2) + 44) = dec := by
    have fit2 := f2.fits
    have abv2 := f2.above
    have span : inAccMem (p 2) (88 + 82) := ⟨abv2, by rw [size2] at fit2; change (S.slots.slotPtr 2).toNat + _ < _; omega⟩
    have sp1 := inAccMem_data_field (off := 44) (w := 1) span (by decide)
    exact (same _ (Nat.le_trans low sp1.1)).trans (f2.readU8 44 (by rw [size2]; decide))
  have b1 : t.readU8 (p 0 + (ABI.accDataOffset + 1)) = bump := by
    rw [dataW]
    have span : inAccMem (p 0) (88 + 136) := ⟨abv0, by rw [e0, zA] at fit0; change (S.slots.slotPtr 0).toNat + _ < _; omega⟩
    have sp1 := inAccMem_data_field (off := 1) (w := 1) span (by decide)
    exact (same _ (Nat.le_trans low sp1.1)).trans ((f0.readU8 1 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact itsBump))
  have rm := h.room
  obtain ⟨u, hu, _⟩ := pdaTransfer_ok S (s := t) (tag := tag) (seed := AccountView.keyPtr (p 0)) (bump := bump) (tok := ⟨6, Li (by decide)⟩)
    (src := ⟨3, Li (by decide)⟩) (mint := ⟨2, Li (by decide)⟩) (dst := ⟨4, Li (by decide)⟩) (auth := ⟨5, Li (by decide)⟩) (amount := n) (decimals := dec)
    (pdaTransferInputs S (by simp) (S.metaWritable ⟨3, Li (by decide)⟩ rfl) (S.metaWritable ⟨4, Li (by decide)⟩ rfl)
      (by
        rw [e3, e4]
        exact ⟨V.owner, h.mintOwner, R.owner, V.size, h.mintSize, R.size, h.mintInit, rfl, V.state, R.state, V.mint, R.mint, V.plain, R.plain,
          L.owned.1, Or.inl (by rw [show v.splDelegateOpt = 0 from L.owned.2.1]; decide), by omega, rm, V.data, R.data⟩))
    plain stack ⟨by rw [tsp]; decide, by rw [tsp]; omega⟩ f0.keySpan
    (by rw [show readPubkey S.slots.sPre (AccountView.keyPtr (p 0)) = k from f0.key]; exact h.derived) h.offCurve
  have next (i : Nat) (hi : i < 7) := S.slots.nextCursor_at (i := i) (Li hi)
  have run : withdraw (p 0) S.slots.progIdPtr (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len m =
      .ok () (u.writeU64 (p 0 + (ABI.accDataOffset + oTaken)) (B.taken + n)) := by
    unfold withdraw
    refine andThen (require_succeeds _ _ _ (by rw [len9]; decide)) ?_
    refine andThen (requireVest_ok f0.marker (f0.owned (by rw [e0]; exact oA)) (f0.dataLen.trans (by rw [e0, zA]; rfl))
      (by rw [dataW]; exact (f0.readU8 0 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact bA))) ?_
    refine andThen (TxForward.fwd_isWritable ..).run ?_
    refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.writable_ne (S.metaWritable ⟨0, Li (by decide)⟩ rfl)))) ?_
    refine andThen (next 0 (by decide)) ?_
    refine andThen (next 1 (by decide)) ?_
    refine andThen (next 2 (by decide)) ?_
    refine andThen (next 3 (by decide)) ?_
    refine andThen (next 4 (by decide)) ?_
    refine andThen (next 5 (by decide)) ?_
    refine andThen (requireKept_ok f1.marker ((f0.readPubkey oOwner (by rw [e0, zA]; decide)).trans
      ((by rw [e0]; exact wA : _ = B.owner).trans f1.key.symm))) ?_
    refine andThen (TxForward.fwd_isSigner ..).run ?_
    refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f1.signer_ne h.signed))) ?_
    refine andThen (requireKept_ok f2.marker ((f0.readPubkey oMint (by rw [e0, zA]; decide)).trans
      ((by rw [e0]; exact itsMint : _ = mint).trans f2.key.symm))) ?_
    refine andThen (requireKept_ok f3.marker ((f0.readPubkey oVault (by rw [e0, zA]; decide)).trans
      ((by rw [e0]; exact vA : _ = B.vault).trans f3.key.symm))) ?_
    refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f4.marker, rfl⟩) ?_
    refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f5.marker, rfl⟩) ?_
    refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨f6.marker, rfl⟩) ?_
    refine andThen (TxForward.fwd_checkTokenProg _ _ f6.key).run ?_
    refine andThen (requireTokenOwned_ok (f2.owner.trans h.mintOwner)) ?_
    refine andThen (requireTokenOwned_ok (f3.owner.trans (by rw [e3]; exact V.owner))) ?_
    refine andThen clock ?_
    refine andThen (a := B.start) (t := t) (congrArg (fun x => SvmStep.ok x t) q1) ?_
    refine andThen (a := B.stop) (t := t) (congrArg (fun x => SvmStep.ok x t) q2) ?_
    refine andThen (a := B.total) (t := t) (congrArg (fun x => SvmStep.ok x t) q3) ?_
    refine andThen (a := B.taken) (t := t) (congrArg (fun x => SvmStep.ok x t) q4) ?_
    refine andThen (a := n) (t := t) (congrArg (fun x => SvmStep.ok x t) i1) ?_
    refine andThen rule ?_
    refine andThen (a := dec) (t := t) (congrArg (fun x => SvmStep.ok x t) d1) ?_
    refine andThen (a := bump) (t := t) (congrArg (fun x => SvmStep.ok x t) b1) ?_
    refine andThen hu ?_
    rfl
  refine ⟨_, run, ?_⟩
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len9]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_right (S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (by decide)),
    ite_eq_left (S.ixTag 0 (by rw [h.size]; decide) h.opcode)]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  exact run

/-- **Every honest withdrawal is accepted.** The network runs the program to its end. After it the vesting account says
that `n` coins more were taken, the vault has exactly `n` coins fewer, the receiver exactly `n` more, and no other account
changed. -/
theorem withdraw_accepted (L : Vesting c progId k B authority v) (h : HonestWithdrawal c progId k mint to authority B bump signers ix n v r) :
    ∃ c' taken v', executeChainTxn c progId entrypoint (withdrawAccounts k B.owner mint B.vault to authority) signers ix = c' ∧
      taken.toNat = B.taken.toNat + n.toNat ∧ Vesting c' progId k { B with taken := taken } authority v' ∧
      v'.splAmount.toNat + n.toNat = v.splAmount.toNat ∧ (c'.acctOrEmpty to).splAmount.toNat = r.splAmount.toNat + n.toNat ∧
      (∀ k' a, k' ≠ k → k' ≠ B.vault → k' ≠ to → c.accts k' = some a → c'.accts k' = some a) := by
  obtain ⟨post, run, all⟩ := withdraw_runs L h
  let metas := withdrawAccounts k B.owner mint B.vault to authority
  have live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0 := fun k' _ a ha => h.live k' a ha
  have runs : executeChainTxn c progId entrypoint metas signers ix = commitTx c metas signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post := all
    simp only [run']
  -- the chain changed: the vesting account counts more
  have changed : commitTx c metas signers post ≠ c := by
    intro e
    obtain ⟨A, hA, _, zA, _, _, _, _, _, _, a128⟩ := L.book
    have b := h.setup.slots
    have P : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := ix_ptr h.setup.bounds
    have z := h.size
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
    have at1 : ((TxBuilderAuto.ixSlice h.setup.slots).ptr + 1).toNat = (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 :=
      u64_add_toNat_noWrap (by change (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + _ < _; omega)
    have nd : ∀ j, h.setup.slots.nonDup j = true := fun _ => rfl
    have W := withdraw_facts h.setup.bounds h.setup.slots (show 7 ≤ 7 by decide) nd (by rw [at1]; omega) (by rw [at1]; omega) run
    dsimp only at W
    obtain ⟨_, _, z3, z4, _, _, _, w0, _, _, ⟨q, pos, _, sum, _, tk⟩, _, _, _, _, _, _, _, _, mem⟩ := W
    have S0 := slot_at h.setup.slots nd (i := 0) (show 0 < 7 by decide)
    have at0 : h.setup.slots.acct ⟨0, show 0 < 7 by decide⟩ = A := acctOrEmpty_eq hA
    rw [at0] at S0
    have s3 := slot_size h.setup.slots nd (i := 3) (show 3 < 7 by decide) z3
    have s4 := slot_size h.setup.slots nd (i := 4) (show 4 < 7 by decide) z4
    have e165 : (165 : UInt64).toNat = 165 := rfl
    have lo0 := S0.lo
    have hi0 := S0.hi
    have far : ∀ x : UInt64, (h.setup.slots.slotPtr 0).toNat ≤ x.toNat → x.toNat < (h.setup.slots.slotPtr 0).toNat + 216 → post.mem x = h.setup.slots.sPre.mem x := fun x x1 x2 => by
      have a3 := apart h.setup.bounds h.setup.slots nd (i := 3) (j := 0) (show 3 < 7 by decide) (show 0 < 7 by decide) (by decide) (x := x) x1 (by rw [at0]; omega)
      have a4 := apart h.setup.bounds h.setup.slots nd (i := 4) (j := 0) (show 4 < 7 by decide) (show 0 < 7 by decide) (by decide) (x := x) x1 (by rw [at0]; omega)
      exact mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have lamAt : (h.setup.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (h.setup.slots.slotPtr 0).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have lam : post.readU64 (h.setup.slots.slotPtr 0 + ABI.accLamportsOffset) = A.lamports :=
      (word_same (by rw [lamAt]; omega) fun x a b => far x (by omega) (by omega)).trans S0.lam
    obtain ⟨A', hA', _, zA', _, _, words⟩ := slot_back h.setup.bounds h.setup.slots nd (i := 0) (show 0 < 7 by decide) hA w0
      (fun x a b => far x (by omega) (by omega)) (fun x a b => far x (by omega) (by omega)) (by rw [lam]; exact h.live _ _ hA)
    have hA'' : c.accts k = some A' := by rw [← e]; exact hA'
    rw [hA] at hA''
    injection hA'' with same
    subst same
    have w1 := words 128 (by omega)
    have w2 := S0.word (o := 128) (by omega)
    have tk' : byteArrayReadU64 A.data 128 = q := w1.trans tk
    have old : h.setup.slots.sPre.readU64 (AccountView.dataPtr (h.setup.slots.slotPtr 0) + oTaken) = byteArrayReadU64 A.data 128 := w2
    rw [old, tk'] at sum
    omega
  obtain ⟨_, _, taken, v', to', _, _, _, sum, _, less, place, more, L', others⟩ :=
    takes_its_share h.setup.bounds h.once runs changed live L rfl
  have : to = to' := Option.some.inj place
  subst this
  rw [h.amount] at sum less more
  exact ⟨_, taken, v', runs, sum, L', less, more.trans (by rw [acctOrEmpty_eq h.toOk.here]), others⟩
end

end Vest
