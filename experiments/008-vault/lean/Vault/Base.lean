/- What one instruction can do to a vault: the statements and the shared lemmas. -/
import Vault.Money
import Vault.RunRest
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LinkedCpiAuto LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vault
open Vault.Program
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-! The instructions that call no other program do the same whatever other programs do. -/

macro "free" : tactic => `(tactic| repeat' first
  | (with_reducible refine SwapCpiFree.bind ?_ (fun _ => ?_))
  | with_reducible exact SwapCpiFree.require _ _ | with_reducible exact SwapCpiFree.pure _ | with_reducible exact SwapCpiFree.loadU64 _ _ | with_reducible exact SwapCpiFree.loadU8 _ _ | with_reducible exact SwapCpiFree.storeU64 _ _ _
  | with_reducible exact SwapCpiFree.stackAlloc _ | with_reducible exact SwapCpiFree.sysGetClock _ | with_reducible exact SwapCpiFree.pubkeyEq _ _ | with_reducible exact SwapCpiFree.nextCursor _
  | with_reducible exact SwapCpiFree.lamports _ | with_reducible exact SwapCpiFree.isSigner _ | with_reducible exact SwapCpiFree.isWritable _ | with_reducible exact SwapCpiFree.dataLen _ | exact SwapCpiFree.requireNonDup _ _ | with_reducible exact SwapCpiFree.rawStoreU64 _ _
  | with_reducible exact SwapCpiFree.readDataU8 _ _ | with_reducible exact SwapCpiFree.readDataU64 _ _ | with_reducible exact SwapCpiFree.checkedAdd64 _ _ | with_reducible exact SwapCpiFree.checkedSub64 _ _ _)
theorem free_withdraw (v p ix n : Ptr) : SwapCpiFree (withdraw v p ix n) := by
  unfold withdraw requireVault requireKept pay AccountView.setLamports
  free
theorem free_draw (v p ix n : Ptr) : SwapCpiFree (draw v p ix n) := by
  unfold draw requireVault requireKept pay AccountView.setLamports
  free

theorem commit_swap (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (post : SvmState) (h : VerifyCpiHandler) (l : List (List UInt8)) :
    commitTx c metas signers (swapCpi h l post) = commitTx c metas signers post := by
  have key : ∀ (am) (as_) (i) (ms) (ss) (m), commitAcctsGo am as_ (swapCpi h l post) i ms ss m = commitAcctsGo am as_ post i ms ss m := by
    intro am as_ i ms ss m
    induction ms generalizing i ss m with
    | nil => cases ss <;> rfl
    | cons a ms ih => cases ss with
      | nil => rfl
      | cons q ss => simp only [commitAcctsGo, ih]; rfl
  unfold commitTx; simp only [key]

section
variable (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
  (nd : ∀ j, b.nonDup j = true)
  (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
include bounds nd

theorem slot_near {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (ne : i ≠ j) {x : Ptr} (h1 : (b.slotPtr i).toNat ≤ x.toNat)
    (h2 : x.toNat < (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size) : ¬ Near b.sPre (b.slotPtr j) x := by
  have S := slot_at b nd hj
  have H := S.hi
  have len : (b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = (b.acct ⟨j, hj⟩).data.size := by
    rw [S.len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold Near
  rw [len]
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := slot_order bounds b nd h hj; omega
  · have := slot_order bounds b nd h hi; omega

theorem slot_fits {j : Nat} (hj : j < metas.length) : Fits b.sPre (b.slotPtr j) := by
  have S := slot_at b nd hj
  have H := S.hi
  have len : (b.sPre.readU64 (b.slotPtr j + ABI.accDataLenOffset)).toNat = (b.acct ⟨j, hj⟩).data.size := by
    rw [S.len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold Fits
  rw [len]
  exact ⟨S.lo, H⟩

theorem not_place {k : Pubkey} {A : ChainAcct} (hA : c.accts k = some A) (own : A.owner = progId) {i j : Nat} (hi : i < metas.length)
    (hj : j < metas.length) (at_ : (metas[i]'hi).key = k) (foreign : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr j)) ≠ progId) : i ≠ j := by
  rintro rfl
  apply foreign
  rw [(slot_at b nd hi).owner]
  subst at_
  exact (congrArg ChainAcct.owner (acctOrEmpty_eq hA)).trans own

/-- Accounts handed to another program are all foreign, so an account of this program is the same after the call. -/
theorem call_same {post : SvmState} {L : List Ptr} (places : ∀ a ∈ L, ∃ j, j < metas.length ∧ a = b.slotPtr j)
    (foreign : ∀ a ∈ L, readPubkey b.sPre (AccountView.ownerPtr a) ≠ progId)
    (F : (∀ a ∈ L, Fits b.sPre a) → ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → (∀ a ∈ L, ¬ Near b.sPre a x) → post.mem x = b.sPre.mem x)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} {A : ChainAcct} (hA : c.accts k = some A) (own : A.owner = progId) :
    (commitTx c metas signers post).accts k = some A := by
  refine same_back bounds b nd hA live fun i hi at_ x h1 h2 => ?_
  have lo := (slot_at b nd hi).lo
  refine F (fun a ha => ?_) x (by omega) (fun a ha => ?_)
  · obtain ⟨j, hj, rfl⟩ := places a ha
    exact slot_fits bounds b nd hj
  · obtain ⟨j, hj, rfl⟩ := places a ha
    have ne := not_place bounds b nd hA own hi hj at_ (foreign _ ha)
    refine slot_near bounds b nd hi hj ne (by omega) ?_
    subst at_
    have : b.acct ⟨i, hi⟩ = A := acctOrEmpty_eq hA
    rw [this]; exact h2

/-- Only the data of the first account changed: every other account is the same. -/
theorem others_same (L0 : 0 < metas.length) {post : SvmState}
    (mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 256) →
      post.mem x = b.sPre.mem x)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} {a : ChainAcct} (ne : k ≠ (metas[0]'L0).key) (ha : c.accts k = some a) :
    (commitTx c metas signers post).accts k = some a := by
  refine same_back bounds b nd ha live ?_
  intro j hj hkj x h1 h2
  have j0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact absurd hkj.symm ne
    · exact h
  have := slot_order bounds b nd j0 hj
  have := (slot_at b nd hj).lo
  exact mem x (by omega) (by omega)
end

/-- Every instruction but `create` begins with these checks. -/
theorem opens {v p : Ptr} {q : Bool} {e : UInt64} {rest : Unit → SolanaM Unit} {s t : SvmState}
    (run : (SolanaM.require q e >>= fun _ => requireVault v p >>= rest) s = .ok () t) :
    readPubkey s (AccountView.ownerPtr v) = readPubkey s p ∧ s.readU64 (v + ABI.accDataLenOffset) = vaultSize ∧
      s.readU8 (v + (ABI.accDataOffset + 0)) = 1 := by
  obtain ⟨_, _, h, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, run, _⟩ := (bind_ok_iff ..).mp run
  unfold SolanaM.require at h
  split at h
  · cases h
    unfold requireVault at run
    svm_symexec run
    exact ⟨by assumption, by assumption, by assumption⟩
  · cases h

theorem here (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) (L0 : 0 < metas.length)
    (h : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 0)) = readPubkey b.sPre b.progIdPtr ∧
      b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = vaultSize ∧ b.sPre.readU8 (b.slotPtr 0 + (ABI.accDataOffset + 0)) = 1) :
    ∃ A, IsVault c progId (metas[0]'L0).key A := by
  obtain ⟨h1, h2, h3⟩ := h
  have S := slot_at b nd L0
  have H := S.hi
  have z : (b.acct ⟨0, L0⟩).data.size = 168 := by
    rw [S.len] at h2
    have := congrArg UInt64.toNat h2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  refine ⟨_, exists_of_size (k := (metas[0]'L0).key) (by change (b.acct ⟨0, L0⟩).data.size ≠ 0; omega), ?_, z, ?_⟩
  · exact S.owner.symm.trans (h1.trans b.lift_progId)
  · have := S.bytes 0 (by omega)
    rw [show b.slotPtr 0 + (ABI.accDataOffset + 0) = AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat 0 from (UInt64.add_assoc ..).symm] at h3
    exact this.symm.trans h3

theorem here_used {b : TxSlotBundle c metas signers ix progId metas.length} (nd : ∀ j, b.nonDup j = true) {L0 : 0 < metas.length} {A : ChainAcct}
    (V : IsVault c progId (metas[0]'L0).key A) : b.sPre.readU8 (b.slotPtr 0 + (ABI.accDataOffset + 0)) = 1 := by
  have S := slot_at b nd L0
  have at0 : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq V.here
  rw [at0] at S
  rw [show b.slotPtr 0 + (ABI.accDataOffset + 0) = AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat 0 from (UInt64.add_assoc ..).symm]
  exact (S.bytes 0 (by rw [V.size]; decide)).trans V.used

/-- What the program ran. -/
theorem dispatch (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length) {h : VerifyCpiHandler} {post : SvmState}
    (run : entrypoint ACC_MEM_LO (b.sPreCpi h) = .ok () post) :
    ∃ ptr len : UInt64,
      (5 ≤ metas.length ∧ create (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) ∨
      (2 ≤ metas.length ∧ withdraw (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) ∨
      (3 ≤ metas.length ∧ Program.set (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) ∨
      (3 ≤ metas.length ∧ draw (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) ∨
      (4 ≤ metas.length ∧ bank (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) ∨
      (11 ≤ metas.length ∧ byteArrayRead ix 0 = 5 ∧ swap (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) ∨
      (7 ≤ metas.length ∧ byteArrayRead ix 0 = 6 ∧ take (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) := by
  have parse := (DispatchAuto.AccountCursorChain.of_valid (b.validInputWithCpi h)).parse
  have few : ∀ k : UInt64, UInt64.ofNat b.specs.length ≥ k → k.toNat ≤ metas.length := fun k hk => by
    have le := bounds.1
    have := UInt64.le_iff_toNat_le.mp hk
    rwa [show b.specs.length = metas.length from txAccSpecs_length c metas signers, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  have need : ∀ {q : Bool} {e : UInt64} {m : SolanaM Unit} {s t : SvmState}, (SolanaM.require q e >>= fun _ => m) s = .ok () t → q = true ∧ m s = .ok () t := by
    intro q e m s t h
    obtain ⟨_, u, h1, h2⟩ := (bind_ok_iff ..).mp h
    obtain ⟨r, rfl⟩ := (require_ok_iff q e _ s u).mp h1
    exact ⟨r, h2⟩
  unfold entrypoint at run
  obtain ⟨⟨n, a0, ixS, pid⟩, s1, h1, run⟩ := (bind_ok_iff ..).mp run
  rw [parse] at h1
  cases h1
  dsimp only at run
  obtain ⟨size, run⟩ := need run
  obtain ⟨op, s2, h2, run⟩ := (bind_ok_iff ..).mp run
  have room : 1 ≤ ix.size := by
    have le := bounds.2.2
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true size)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  have code : op = byteArrayRead ix 0 := (SvmStep.ok.inj h2).1.symm.trans (byte0 bounds b room rfl)
  obtain rfl : b.sPreCpi h = s2 := (SvmStep.ok.inj h2).2
  refine ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size, ?_⟩
  split at run
  · obtain ⟨L, run⟩ := need run
    exact .inl ⟨few _ (of_decide_eq_true L), run⟩
  split at run
  · obtain ⟨L, run⟩ := need run
    exact .inr (.inl ⟨few _ (of_decide_eq_true L), run⟩)
  split at run
  · obtain ⟨L, run⟩ := need run
    exact .inr (.inr (.inl ⟨few _ (of_decide_eq_true L), run⟩))
  split at run
  · obtain ⟨L, run⟩ := need run
    exact .inr (.inr (.inr (.inl ⟨few _ (of_decide_eq_true L), run⟩)))
  split at run
  · obtain ⟨L, run⟩ := need run
    exact .inr (.inr (.inr (.inr (.inl ⟨few _ (of_decide_eq_true L), run⟩))))
  split at run
  · rename_i o
    obtain ⟨L, run⟩ := need run
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨few _ (of_decide_eq_true L), code ▸ eq_of_beq o, run⟩)))))
  split at run
  · rename_i o
    obtain ⟨L, run⟩ := need run
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨few _ (of_decide_eq_true L), code ▸ eq_of_beq o, run⟩)))))
  · cases run

/-- A transaction to the program at `progId` that turns the chain `c` into `c'`. -/
structure Tx (c c' : Chain) (progId : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  /-- it fits the network's limits -/
  bounds : AgaveTxBounds c metas signers ix
  /-- no account is listed twice -/
  once : (metas.map TxAccMeta.key).Nodup
  /-- the accounts it may write hold some lamports, as every account on the network does -/
  live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
  /-- the vault program is not the System program -/
  notSystem : progId ≠ systemProgId
  /-- at least one account is listed -/
  some_ : 0 < metas.length
  /-- the network runs the program; the programs it calls may do anything the network lets them (`other` is any) -/
  exec : ∃ other : VerifyCpiHandler, executeChainTxnWithCpi c progId entrypoint metas signers ix other = c'

/-- What an accepted instruction did to the vault `k`: from `A` to `A'`. -/
inductive Did (c c' : Chain) (signers : List Pubkey) (k : Pubkey) (A A' : ChainAcct) : Prop where
  /-- nothing, or it got lamports: every setting and the count are the same -/
  | kept (data : A'.data = A.data) (more : A.lamports.toNat ≤ A'.lamports.toNat)
  /-- the owner set a trader and the limits; the lamports are the same -/
  | limits (owner : ownerOf A ∈ signers) (lamports : A'.lamports = A.lamports)
      (rest : ∀ i, i < 168 → ¬ (40 ≤ i ∧ i < 72) → ¬ (136 ≤ i ∧ i < 152) → byteArrayRead A'.data i = byteArrayRead A.data i)
  /-- the owner took lamports out, to the owner's own account -/
  | withdrawn (amt : Nat) (owner : ownerOf A ∈ signers) (paid : Paid c c' k (ownerOf A) A A' amt 160)
  /-- the trader moved lamports to this vault's till, within the limits, and the next time is `gap` later -/
  | drawn (amt : Nat) (trader : traderOf A ∈ signers) (paid : Paid c c' k (tillOf A) A A' amt 152)
      (small : amt ≤ (maxOf A).toNat) (due : nextOf A ≤ c.unixTimestamp)
      (next : (nextOf A').toNat = c.unixTimestamp.toNat + (gapOf A).toNat)

/-- Another account than the one that paid: same data, not fewer lamports. -/
theorem Paid.other {k k0 to : Pubkey} {A0 A0' A : ChainAcct} {amt off : Nat} (P : Paid c c' k0 to A0 A0' amt off) (ne : k ≠ k0)
    (hA : c.accts k = some A) : ∃ A', c'.accts k = some A' ∧ A'.owner = A.owner ∧ A'.data = A.data ∧ A.lamports.toNat ≤ A'.lamports.toNat := by
  obtain ⟨a', h1, h2, h3, h4⟩ := P.others k A ne hA
  refine ⟨a', h1, h2, h3, ?_⟩
  by_cases e : k = to
  · have := P.more
    subst e
    rw [show c'.acctOrEmpty k = a' from acctOrEmpty_eq h1, show c.acctOrEmpty k = A from acctOrEmpty_eq hA] at this
    omega
  · rw [h4 e]; exact Nat.le_refl _

theorem IsVault.stays {k : Pubkey} {A A' : ChainAcct} (V : IsVault c progId k A) (h : c'.accts k = some A') (o : A'.owner = A.owner)
    (d : A'.data = A.data) : IsVault c' progId k A' := ⟨h, o.trans V.ours, by rw [d]; exact V.size, by rw [d]; exact V.used⟩

theorem near_cpi (b : TxSlotBundle c metas signers ix progId metas.length) (h : VerifyCpiHandler) (a x : Ptr) :
    Near (b.sPreCpi h) a x = Near b.sPre a x := by unfold Near; rw [b.sPreCpi_readU64]
theorem fits_cpi (b : TxSlotBundle c metas signers ix progId metas.length) (h : VerifyCpiHandler) (a : Ptr) :
    Fits (b.sPreCpi h) a = Fits b.sPre a := by unfold Fits; rw [b.sPreCpi_readU64]
end Vault
