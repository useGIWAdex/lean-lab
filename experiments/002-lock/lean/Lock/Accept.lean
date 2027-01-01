/-
  Instruction 1, the other direction: after the date the program accepts the owner's withdrawal.

  `Whole.lean` says that nothing leaves the vault before the date. This file says that the tokens are not stuck after it:
  if the date has come and the owner signs, the program runs to its end, its call to the token program included, and the
  receiver gets everything the vault holds.
-/
import Lock.Stays
import Lock.Start
import LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveAuto
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
namespace Lock
open Lock.Program
set_option maxHeartbeats 2000000

/-- One step that succeeds, and then the rest. -/
theorem andThen {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t u : SvmState} {a : α} {r : β}
    (h : m s = .ok a t) (next : f a t = .ok r u) : (m >>= f) s = .ok r u := (bind_ok_iff ..).mpr ⟨a, t, h, next⟩

/-- The accounts of a withdrawal, in the order the client sends them; `true` = the transaction may write it. -/
def unlockAccounts (k owner mint vault to authority : Pubkey) : List TxAccMeta :=
  [⟨k, false⟩, ⟨owner, false⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨to, true⟩, ⟨authority, false⟩, ⟨splTokenProgId, false⟩]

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

/-- An honest withdrawal from the lock at `k`, after its date. -/
structure HonestUnlock (c : Chain) (progId k owner mint vault to authority : Pubkey) (date : UInt64) (bump : UInt8) (signers : List Pubkey)
    (ix : ByteArray) (v r : ChainAcct) : Prop where
  /-- no account holds more data than the network allows (10 MiB) -/
  sizes : ∀ m ∈ unlockAccounts k owner mint vault to authority, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the seven accounts are seven different accounts -/
  once : ((unlockAccounts k owner mint vault to authority).map TxAccMeta.key).Nodup
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the owner written in the lock signed -/
  itsOwner : byteArrayReadPubkey (c.acctOrEmpty k).data 72 = owner
  signed : owner ∈ signers
  /-- the instruction data is one byte: the number 1 -/
  size : ix.size = 1
  opcode : byteArrayRead ix 0 = 1
  /-- the date has come -/
  due : date ≤ c.unixTimestamp
  /-- the network's clock shows a date: it is a signed number and not negative -/
  clock : c.unixTimestamp ≤ maxDate
  /-- the coin is the one written in the lock: an initialized mint of the token program -/
  itsMint : byteArrayReadPubkey (c.acctOrEmpty k).data 8 = mint
  mintOwner : (c.acctOrEmpty mint).owner = splTokenProgId
  mintSize : (c.acctOrEmpty mint).data.size = 82
  mintInit : byteArrayRead (c.acctOrEmpty mint).data 45 = 1
  /-- the vault is usable: nobody has frozen it -/
  vaultOk : Usable c mint vault v
  /-- the receiver's account of the coin is usable too, and has room for everything in the vault -/
  toOk : Usable c mint to r
  room : r.splAmount.toNat + v.splAmount.toNat < 2 ^ 64
  /-- the vault's authority is the address derived from "lock", the lock and the bump written in it (`create` checks it),
  and it is not on the curve, so that nobody can have a key for it -/
  itsBump : byteArrayRead (c.acctOrEmpty k).data 1 = bump
  derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority
  offCurve : ConcreteIsOffCurvePda authority

/-- After the date the lock is open, and asking the clock changes nothing above the stack. -/
theorem requireOpen_ok {s : SvmState} {v : Ptr} {date : UInt64} (sp : s.stackSp = STACK_MEM_HI)
    (is : s.readU64 (v + (ABI.accDataOffset + oDate)) = date) (due : date ≤ s.unixTimestamp) (real : s.unixTimestamp ≤ maxDate) :
    ∃ t, requireOpen v s = .ok () t ∧ PlainStep s t ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 40 := by
  obtain ⟨p, hp⟩ : ∃ p : UInt64, p = STACK_MEM_HI - 40 := ⟨_, rfl⟩
  have at_ : p.toNat = STACK_MEM_HI.toNat - 40 := by rw [hp]; decide
  rw [← hp]
  let s1 : SvmState := { s with stackSp := p }
  obtain ⟨rc, t, run, rc0, sp', _, _, _, _, now⟩ := TxForward.fwd_getClock p s1 (by rw [hp]; decide) (by rw [at_]; decide) (by rw [at_]; decide)
  subst rc0
  have all : requireOpen v s = .ok () t := by
    unfold requireOpen
    refine andThen (a := date) (t := s) (congrArg (fun x => SvmStep.ok x s) is) ?_
    refine andThen (a := p) (t := s1) ?_ ?_
    · exact (stackAlloc_ok_iff ..).mpr ⟨by rw [sp, hp]; decide, rfl⟩
    refine andThen run.run ?_
    refine andThen (require_succeeds _ _ _ rfl) ?_
    refine andThen (a := s.unixTimestamp) (t := t) (congrArg (fun x => SvmStep.ok x t) now) ?_
    refine andThen (require_succeeds _ _ _ (decide_eq_true due)) ?_
    exact require_succeeds _ _ _ (decide_eq_true real)
  refine ⟨t, all, ?_, run.mem, sp'⟩
  have h := run.run
  unfold getClock sysGetClock at h
  repeat' split at h
  all_goals
    cases h
    try exact ⟨_, _, rfl⟩

theorem requireLock_ok {m : SvmState} {v progId : Ptr} (h0 : m.mem v = ABI.nonDupMarker)
    (h2 : readPubkey m (AccountView.ownerPtr v) = readPubkey m progId)
    (h3 : m.readU64 (v + ABI.accDataLenOffset) = 112) (h4 : m.readU8 (v + (ABI.accDataOffset + 0)) = 1) :
    requireLock v progId m = .ok () m := by
  unfold requireLock
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨h0, rfl⟩) ?_
  refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ h2).run ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (TxForward.fwd_dataLen ..).run ?_
  refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr h3)) ?_
  refine andThen (a := m.readU8 (v + (ABI.accDataOffset + 0))) (t := m) rfl ?_
  exact require_succeeds _ _ _ (beq_iff_eq.mpr h4)

/-- The step from one account to the next reads two places, and gives the same in every state that agrees there. -/
theorem nextCursor_same {s t : SvmState} {a q : Ptr} (h : AccountView.nextCursor a s = .ok q s) (h8 : t.readU8 a = s.readU8 a)
    (h64 : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset)) : AccountView.nextCursor a t = .ok q t := by
  unfold AccountView.nextCursor at h ⊢
  obtain ⟨d, _, hd, h⟩ := (bind_ok_iff ..).mp h
  cases hd
  refine andThen (a := s.readU8 a) (t := t) (congrArg (fun x => SvmStep.ok x t) h8) ?_
  split at h <;> rename_i cond
  · rw [ite_eq_left cond]
    obtain ⟨l, _, hl, h⟩ := (bind_ok_iff ..).mp h
    cases hl
    refine andThen (a := s.readU64 (a + ABI.accDataLenOffset)) (t := t) (congrArg (fun x => SvmStep.ok x t) h64) ?_
    have := (SvmStep.ok.inj h).1
    subst this; rfl
  · rw [ite_eq_right cond]
    have := (SvmStep.ok.inj h).1
    subst this; rfl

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
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Two accounts of a transaction don't share a byte. -/
theorem apart (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (ne : j ≠ i) {x : UInt64} (x1 : (b.slotPtr j).toNat ≤ x.toNat)
    (x2 : x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size) :
    ¬ ((b.slotPtr i).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size) := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := slot_order bounds b nd h hi; omega
  · have := slot_order bounds b nd h hj; omega
end

section
variable {c : Chain} {progId k owner mint vault to authority : Pubkey} {date : UInt64} {bump : UInt8} {signers : List Pubkey} {ix : ByteArray}
  {v r : ChainAcct}

theorem HonestUnlock.setup (h : HonestUnlock c progId k owner mint vault to authority date bump signers ix v r) :
    LocalTxSetup c (unlockAccounts k owner mint vault to authority) signers ix progId :=
  ⟨h.sizes, show 7 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, h.once⟩

/-- The program runs to its end. In memory the two balances changed, and nothing else above the stack. -/
theorem unlock_runs (L : Locked c progId k date vault authority v)
    (h : HonestUnlock c progId k owner mint vault to authority date bump signers ix v r) :
    ∃ post, entrypoint ACC_MEM_LO h.setup.slots.sPre = .ok () post ∧
      splBalance post (h.setup.slots.slotPtr 3) = v.splAmount - v.splAmount ∧
      splBalance post (h.setup.slots.slotPtr 4) = r.splAmount + v.splAmount ∧
      MemStackOr h.setup.slots.sPre post (transferBalanceWrites (h.setup.slots.slotPtr 3) (h.setup.slots.slotPtr 4)) := by
  generalize h.setup = S
  obtain ⟨A, hA, oA, zA, bA, vA, dA⟩ := L.lock
  have kA := acctOrEmpty_eq hA
  have itsMint := h.itsMint
  have itsBump := h.itsBump
  have itsOwner := h.itsOwner
  rw [kA] at itsMint itsBump itsOwner
  have V := h.vaultOk
  have R := h.toOk
  have Li {i : Nat} (hi : i < 7) : i < (unlockAccounts k owner mint vault to authority).length := hi
  have f0 := S.facts 0 (Li (by decide))
  have f1 := S.facts 1 (Li (by decide))
  have f2 := S.facts 2 (Li (by decide))
  have f3 := S.facts 3 (Li (by decide))
  have f4 := S.facts 4 (Li (by decide))
  have f5 := S.facts 5 (Li (by decide))
  have f6 := S.facts 6 (Li (by decide))
  have e0 : S.slots.acct ⟨0, Li (by decide)⟩ = A := (S.acct_eq ⟨0, Li (by decide)⟩ k).trans kA
  have e3 : S.slots.acct ⟨3, Li (by decide)⟩ = v := (S.acct_eq ⟨3, Li (by decide)⟩ vault).trans (acctOrEmpty_eq V.here)
  have e4 : S.slots.acct ⟨4, Li (by decide)⟩ = r := (S.acct_eq ⟨4, Li (by decide)⟩ to).trans (acctOrEmpty_eq R.here)
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have when_ : m.readU64 (p 0 + (ABI.accDataOffset + oDate)) = date := by
    rw [dataW]; exact (f0.readU64 oDate (by rw [e0, zA]; decide)).trans (by rw [e0]; exact dA)
  obtain ⟨t, clock, plain, stack, sp⟩ := requireOpen_ok (s := m) (v := p 0) rfl when_ h.due h.clock
  have same := stackOnly_iff.mp stack
  have tsp : t.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by rw [sp]; decide
  -- what the program reads after the clock is what was there before
  have hdr (i : Nat) (hi : i < 7) : inAccMem (p i) 88 := ⟨(S.facts i (Li hi)).above, by
    have := (S.facts i (Li hi)).fits; change (S.slots.slotPtr i).toNat + _ < _; omega⟩
  have mark (i : Nat) (hi : i < 7) : t.mem (p i) = ABI.nonDupMarker :=
    (same _ (Nat.le_trans low (hdr i hi).1)).trans (S.facts i (Li hi)).marker
  have keyOf (i : Nat) (hi : i < 7) : readPubkey t (AccountView.keyPtr (p i)) = readPubkey m (AccountView.keyPtr (p i)) :=
    (stackOnly_preserves_hdr stack (hdr i hi)).key
  have ownOf (i : Nat) (hi : i < 7) : readPubkey t (AccountView.ownerPtr (p i)) = readPubkey m (AccountView.ownerPtr (p i)) :=
    stackOnly_preserves_readPubkey stack (inAccMem_hdr_owner (hdr i hi))
  have span0 : inAccMem (p 0) (88 + 112) := ⟨f0.above, by
    have := f0.fits; rw [e0, zA] at this; change (S.slots.slotPtr 0).toNat + _ < _; omega⟩
  have kept (o : UInt64) (ho : o.toNat + 32 ≤ 112) : readPubkey t (AccountView.dataPtr (p 0) + o) = byteArrayReadPubkey A.data o.toNat :=
    (stackOnly_preserves_readPubkey stack (inAccMem_data_field span0 ho)).trans
      ((f0.readPubkey o (by rw [e0, zA]; exact ho)).trans (by rw [e0]))
  have next (i : Nat) (hi : i < 6) : AccountView.nextCursor (p i) t = .ok (p (i + 1)) t := by
    have l := (hdr i (by omega)).1
    have l' := (hdr i (by omega)).2
    have e80 : (p i + ABI.accDataLenOffset).toNat = (p i).toNat + 80 := u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    exact nextCursor_same (S.slots.nextCursor_at (i := i) (Li (by omega))) (same _ (Nat.le_trans low l))
      (stackOnly_preserves_readU64 stack ⟨by rw [e80]; omega, by rw [e80]; omega⟩)
  have sign : t.readU8 (p 1 + ABI.accIsSignerOffset) ≠ 0 := by
    have l := (hdr 1 (by decide)).1
    have l' := (hdr 1 (by decide)).2
    have e1 : (p 1 + ABI.accIsSignerOffset).toNat = (p 1).toNat + 1 := u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
    rw [show t.readU8 (p 1 + ABI.accIsSignerOffset) = m.readU8 (p 1 + ABI.accIsSignerOffset) from same _ (by rw [e1]; omega)]
    exact f1.signer_ne h.signed
  have a1 : t.readU64 (AccountView.dataPtr (p 3) + 64) = v.splAmount := by
    have span : inAccMem (p 3) (88 + 165) := ⟨f3.above, by
      have := f3.fits; rw [e3, V.size] at this; change (S.slots.slotPtr 3).toNat + _ < _; omega⟩
    rw [stackOnly_preserves_readU64 stack (inAccMem_data_field span (by decide))]
    exact (f3.readU64 64 (by rw [e3, V.size]; decide)).trans (by rw [e3]; rfl)
  let dec := byteArrayRead (c.acctOrEmpty mint).data 44
  have size2 : (S.slots.acct ⟨2, Li (by decide)⟩).data.size = 82 := h.mintSize
  have d1 : t.readU8 (AccountView.dataPtr (p 2) + 44) = dec := by
    have span : inAccMem (p 2) (88 + 82) := ⟨f2.above, by
      have := f2.fits; rw [size2] at this; change (S.slots.slotPtr 2).toNat + _ < _; omega⟩
    have sp1 := inAccMem_data_field (off := 44) (w := 1) span (by decide)
    exact (same _ (Nat.le_trans low sp1.1)).trans (f2.readU8 44 (by rw [size2]; decide))
  have b1 : t.readU8 (p 0 + (ABI.accDataOffset + 1)) = bump := by
    rw [dataW]
    have sp1 := inAccMem_data_field (off := 1) (w := 1) span0 (by decide)
    exact (same _ (Nat.le_trans low sp1.1)).trans ((f0.readU8 1 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact itsBump))
  obtain ⟨u, hu, debit, credit, mem, _⟩ := pdaTransfer_ok S (s := t) (tag := tag) (seed := AccountView.keyPtr (p 0)) (bump := bump)
    (tok := ⟨6, Li (by decide)⟩) (src := ⟨3, Li (by decide)⟩) (mint := ⟨2, Li (by decide)⟩) (dst := ⟨4, Li (by decide)⟩) (auth := ⟨5, Li (by decide)⟩)
    (amount := v.splAmount) (decimals := dec)
    (pdaTransferInputs S (by simp) (S.metaWritable ⟨3, Li (by decide)⟩ rfl) (S.metaWritable ⟨4, Li (by decide)⟩ rfl)
      (by
        rw [e3, e4]
        exact ⟨V.owner, h.mintOwner, R.owner, V.size, h.mintSize, R.size, h.mintInit, rfl, V.state, R.state, V.mint, R.mint, V.plain, R.plain,
          L.owned.1, Or.inl (by rw [show v.splDelegateOpt = 0 from L.owned.2]; decide), Nat.le_refl _, h.room, V.data, R.data⟩))
    plain stack ⟨by rw [tsp]; decide, by rw [tsp]; omega⟩ f0.keySpan
    (by rw [show readPubkey S.slots.sPre (AccountView.keyPtr (p 0)) = k from f0.key]; exact h.derived) h.offCurve
  have b3 : splBalance S.slots.sPre (p 3) = v.splAmount := (f3.splAmount (by rw [e3, V.size]; decide)).trans (by rw [e3])
  have b4 : splBalance S.slots.sPre (p 4) = r.splAmount := (f4.splAmount (by rw [e4, R.size]; decide)).trans (by rw [e4])
  refine ⟨u, ?_, debit.trans (congrArg (· - v.splAmount) b3), credit.trans (congrArg (· + v.splAmount) b4), mem⟩
  have len1 : (TxBuilderAuto.ixSlice S.slots).len = 1 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  unfold entrypoint
  refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
  refine andThen (require_succeeds _ _ _ (by rw [len1]; decide)) ?_
  refine andThen (TxForward.fwd_loadU8 ..).run ?_
  rw [ite_eq_right (S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (by decide)),
    ite_eq_left (S.ixTag 0 (by rw [h.size]; decide) h.opcode)]
  refine andThen (require_succeeds _ _ _ rfl) ?_
  unfold withdraw
  refine andThen (requireLock_ok f0.marker (f0.owned (by rw [e0]; exact oA)) (f0.dataLen.trans (by rw [e0, zA]; rfl))
    (by rw [dataW]; exact (f0.readU8 0 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact bA))) ?_
  refine andThen clock ?_
  refine andThen (next 0 (by decide)) ?_
  refine andThen (next 1 (by decide)) ?_
  refine andThen (next 2 (by decide)) ?_
  refine andThen (next 3 (by decide)) ?_
  refine andThen (next 4 (by decide)) ?_
  refine andThen (next 5 (by decide)) ?_
  refine andThen (requireKept_ok (mark 1 (by decide)) ((kept oOwner (by decide)).trans (itsOwner.trans ((keyOf 1 (by decide)).trans f1.key).symm))) ?_
  refine andThen (TxForward.fwd_isSigner ..).run ?_
  refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr sign)) ?_
  refine andThen (requireKept_ok (mark 2 (by decide)) ((kept oMint (by decide)).trans (itsMint.trans ((keyOf 2 (by decide)).trans f2.key).symm))) ?_
  refine andThen (requireKept_ok (mark 3 (by decide)) ((kept oVault (by decide)).trans (vA.trans ((keyOf 3 (by decide)).trans f3.key).symm))) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark 4 (by decide), rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark 5 (by decide), rfl⟩) ?_
  refine andThen ((AccountView.requireNonDup_ok_iff ..).mpr ⟨mark 6 (by decide), rfl⟩) ?_
  refine andThen (TxForward.fwd_checkTokenProg _ _ ((keyOf 6 (by decide)).trans f6.key)).run ?_
  refine andThen (requireTokenOwned_ok ((ownOf 2 (by decide)).trans (f2.owner.trans h.mintOwner))) ?_
  refine andThen (requireTokenOwned_ok ((ownOf 3 (by decide)).trans (f3.owner.trans (by rw [e3]; exact V.owner)))) ?_
  refine andThen (a := v.splAmount) (t := t) (congrArg (fun x => SvmStep.ok x t) a1) ?_
  refine andThen (a := dec) (t := t) (congrArg (fun x => SvmStep.ok x t) d1) ?_
  refine andThen (a := bump) (t := t) (congrArg (fun x => SvmStep.ok x t) b1) ?_
  exact hu

/-- **After the date the owner's withdrawal is accepted.** The network runs the program to its end. After it the vault is
empty, the receiver has everything that was in it, and no other account changed. -/
theorem unlock_accepted (L : Locked c progId k date vault authority v)
    (h : HonestUnlock c progId k owner mint vault to authority date bump signers ix v r) :
    ∃ c' v' r', executeChainTxn c progId entrypoint (unlockAccounts k owner mint vault to authority) signers ix = c' ∧
      c'.accts vault = some v' ∧ v'.splAmount.toNat = 0 ∧
      c'.accts to = some r' ∧ r'.splAmount.toNat = r.splAmount.toNat + v.splAmount.toNat ∧
      (∀ k' a, k' ≠ vault → k' ≠ to → c.accts k' = some a → c'.accts k' = some a) := by
  obtain ⟨post, run, bv, br, mem⟩ := unlock_runs L h
  have bounds := h.setup.bounds
  have live : ∀ k', metaIsWritable (unlockAccounts k owner mint vault to authority) k' = true → ∀ a, c.accts k' = some a → a.lamports ≠ 0 :=
    fun k' _ a ha => h.live k' a ha
  have V := h.vaultOk
  have R := h.toOk
  have runs : executeChainTxn c progId entrypoint (unlockAccounts k owner mint vault to authority) signers ix =
      commitTx c (unlockAccounts k owner mint vault to authority) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (unlockAccounts k owner mint vault to authority) signers ix progId) = .ok () post := run
    simp only [run']
  have w3 := h.setup.metaWritable ⟨3, show 3 < 7 by decide⟩ rfl
  have w4 := h.setup.metaWritable ⟨4, show 4 < 7 by decide⟩ rfl
  have nd : ∀ j, h.setup.slots.nonDup j = true := fun _ => rfl
  revert bv br mem nd
  generalize h.setup.slots = b
  intro bv br mem nd
  have S3 := slot_at b nd (i := 3) (show 3 < 7 by decide)
  have S4 := slot_at b nd (i := 4) (show 4 < 7 by decide)
  have at3 : b.acct ⟨3, show 3 < 7 by decide⟩ = v := acctOrEmpty_eq V.here
  have at4 : b.acct ⟨4, show 4 < 7 by decide⟩ = r := acctOrEmpty_eq R.here
  rw [at3] at S3
  rw [at4] at S4
  have zv := V.size
  have zr := R.size
  have hi3 := S3.hi; have lo3 := S3.lo; have dp3 := S3.dp
  have hi4 := S4.hi; have lo4 := S4.lo; have dp4 := S4.dp
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have w3' : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), dp3, e64]
  have w4' : (AccountView.dataPtr (b.slotPtr 4) + 64).toNat = (b.slotPtr 4).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), dp4, e64]
  have keep : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 3).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 160) →
      ¬ ((b.slotPtr 4).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 160) → post.mem x = b.sPre.mem x := fun x hx a3 a4 => mem x (by
    rintro (w | w | w)
    · omega
    · have w : inSpan (AccountView.dataPtr (b.slotPtr 3) + 64) 8 x := w
      unfold inSpan at w; omega
    · have w : inSpan (AccountView.dataPtr (b.slotPtr 4) + 64) 8 x := w
      unfold inSpan at w; omega)
  have n34 : ∀ x : UInt64, (b.slotPtr 4).toNat ≤ x.toNat → x.toNat < (b.slotPtr 4).toNat + 253 →
      ¬ ((b.slotPtr 3).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 253) := fun x x1 x2 => by
    have a := apart bounds b nd (i := 3) (j := 4) (show 3 < 7 by decide) (show 4 < 7 by decide) (by decide) (x := x) x1 (by rw [at4]; omega)
    rw [at3] at a; omega
  have lamAt (i : Nat) (hi : (b.slotPtr i).toNat + 88 < 2 ^ 64) : (b.slotPtr i + ABI.accLamportsOffset).toNat = (b.slotPtr i).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have lam3 : post.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) = v.lamports :=
    (word_same (by rw [lamAt 3 (by omega)]; omega) fun x x1 x2 => by
      rw [lamAt 3 (by omega)] at x1 x2
      have := n34 x
      exact keep x (by omega) (by omega) (by omega)).trans S3.lam
  have lam4 : post.readU64 (b.slotPtr 4 + ABI.accLamportsOffset) = r.lamports :=
    (word_same (by rw [lamAt 4 (by omega)]; omega) fun x x1 x2 => by
      rw [lamAt 4 (by omega)] at x1 x2
      have := n34 x
      exact keep x (by omega) (by omega) (by omega)).trans S4.lam
  obtain ⟨v', hv', _, _, _, _, words3⟩ := slot_back bounds b nd (i := 3) (show 3 < 7 by decide) V.here w3
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega))
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega)) (by rw [lam3]; exact h.live _ _ V.here)
  obtain ⟨r', hr', _, _, _, _, words4⟩ := slot_back bounds b nd (i := 4) (show 4 < 7 by decide) R.here w4
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega))
    (fun x a a' => by have := n34 x; exact keep x (by omega) (by omega) (by omega)) (by rw [lam4]; exact h.live _ _ R.here)
  refine ⟨_, v', r', runs, hv', ?_, hr', ?_, fun k' a n3 n4 ha => same_back bounds b nd ha live fun j hj e x x1 x2 => ?_⟩
  · have := (words3 64 (by omega)).trans bv
    change (byteArrayReadU64 v'.data 64).toNat = 0
    rw [this, UInt64.sub_self]; rfl
  · have := (words4 64 (by omega)).trans br
    change (byteArrayReadU64 r'.data 64).toNat = _
    rw [this]; exact u64_add_toNat_noWrap h.room
  · have atj : b.acct ⟨j, hj⟩ = a := by subst e; exact acctOrEmpty_eq ha
    have j3 : j ≠ 3 := by rintro rfl; exact n3 e.symm
    have j4 : j ≠ 4 := by rintro rfl; exact n4 e.symm
    have a3 := apart bounds b nd (i := 3) (j := j) (show 3 < 7 by decide) hj j3 (x := x) (by omega) (by rw [atj]; omega)
    have a4 := apart bounds b nd (i := 4) (j := j) (show 4 < 7 by decide) hj j4 (x := x) (by omega) (by rw [atj]; omega)
    rw [at3] at a3
    rw [at4] at a4
    have := (slot_at b nd hj).lo
    exact keep x (by omega) (by omega) (by omega)
end

end Lock
