/-
  Instruction 1, the other direction: the program accepts every honest withdrawal.

  `DidWithdraw.lean` says what an accepted withdrawal does. This file says that an honest one is accepted: if the account
  is a vault, its owner signed, and something stays in it, then the program runs to its end and the owner gets exactly
  the SOL they asked for.
-/
import Vault.Money
import LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
namespace Vault
open Vault.Program
set_option maxHeartbeats 2000000

/-- One step that succeeds, and then the rest. -/
theorem andThen {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t u : SvmState} {a : α} {r : β}
    (h : m s = .ok a t) (next : f a t = .ok r u) : (m >>= f) s = .ok r u := (bind_ok_iff ..).mpr ⟨a, t, h, next⟩

/-- The accounts of a withdrawal, in the order the client sends them; `true` = the transaction may write it. -/
def withdrawAccounts (k owner : Pubkey) : List TxAccMeta := [⟨k, true⟩, ⟨owner, true⟩]

/-- An honest withdrawal of `n` lamports from the vault `A` at `k`. -/
structure HonestWithdrawal (c : Chain) (k owner : Pubkey) (signers : List Pubkey) (ix : ByteArray) (n : UInt64) (A : ChainAcct) : Prop where
  /-- no account holds more data than the network allows (10 MiB); for the vault this is known -/
  ownerSize : (c.acctOrEmpty owner).data.size ≤ MAX_PERMITTED_DATA_LENGTH
  /-- the vault isn't its own owner -/
  apart : k ≠ owner
  /-- the accounts that exist hold some lamports, as every account on the network does -/
  live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0
  /-- the owner written in the vault signed -/
  itsOwner : ownerOf A = owner
  signed : owner ∈ signers
  /-- the instruction data is 9 bytes: the number 1 and the lamports -/
  size : ix.size = 9
  opcode : byteArrayRead ix 0 = 1
  amount : byteArrayReadU64 ix 1 = n
  /-- at least one lamport stays in the vault. (The network also refuses a transaction that leaves an account with less than
  its storage deposit. That rule is outside the program and this model; who leaves the deposit in the vault meets it.) -/
  left : n.toNat < A.lamports.toNat
  /-- the owner's lamports still fit in 64 bits afterwards (all SOL there is fits 30 times) -/
  room : (c.acctOrEmpty owner).lamports.toNat + n.toNat < 2 ^ 64
  /-- so does everything the owner ever took out of this vault -/
  count : (outOf A).toNat + n.toNat < 2 ^ 64

section
variable {c : Chain} {k owner progId : Pubkey} {signers : List Pubkey} {ix : ByteArray} {n : UInt64} {A : ChainAcct}

theorem HonestWithdrawal.setup (h : HonestWithdrawal c k owner signers ix n A) (V : IsVault c progId k A) :
    LocalTxSetup c (withdrawAccounts k owner) signers ix progId :=
  ⟨fun m hm => by
      simp only [withdrawAccounts, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [acctOrEmpty_eq V.here, V.size]; decide
      · exact h.ownerSize,
    show 2 ≤ MAX_TX_ACCOUNTS by decide, by rw [h.size]; decide, by simp [withdrawAccounts, h.apart]⟩

theorem dataW (p o : UInt64) : p + (ABI.accDataOffset + o) = AccountView.dataPtr p + o := (UInt64.add_assoc ..).symm

theorem requireVault_ok {m : SvmState} {v progId : Ptr} (h0 : m.mem v = ABI.nonDupMarker)
    (h2 : readPubkey m (AccountView.ownerPtr v) = readPubkey m progId)
    (h3 : m.readU64 (v + ABI.accDataLenOffset) = 168) (h4 : m.readU8 (v + (ABI.accDataOffset + 0)) = 1) :
    requireVault v progId m = .ok () m := by
  unfold requireVault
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

theorem pay_ok {m : SvmState} {v to : AccountView} {n off value : UInt64}
    (less : n.toNat < (m.readU64 (v + ABI.accLamportsOffset)).toNat)
    (fits : (m.readU64 (to + ABI.accLamportsOffset)).toNat + n.toNat < 2 ^ 64) : ∃ post, pay v to n off value m = .ok () post := by
  refine ⟨((m.writeU64 (v + ABI.accLamportsOffset) (m.readU64 (v + ABI.accLamportsOffset) - n)).writeU64 (to + ABI.accLamportsOffset)
    (m.readU64 (to + ABI.accLamportsOffset) + n)).writeU64 (AccountView.dataPtr v + off) value, ?_⟩
  unfold pay
  refine andThen (a := m.readU64 (v + ABI.accLamportsOffset)) (t := m) rfl ?_
  refine andThen (TxForward.fwd_checkedSub64 _ _ _ _ (by omega)).run ?_
  refine andThen (a := m.readU64 (to + ABI.accLamportsOffset)) (t := m) rfl ?_
  refine andThen (TxForward.fwd_checkedAdd64 _ _ _ fits).run ?_
  refine andThen (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_))) ?_
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    change 0 < _; omega
  rfl

/-- **Every honest withdrawal is accepted.** The network runs the program to its end, and after it the owner has exactly
`n` more lamports and the vault exactly `n` fewer. In the vault only the count of what was taken out changed, and no other
account changed (`Paid`). -/
theorem withdraw_accepted (V : IsVault c progId k A) (h : HonestWithdrawal c k owner signers ix n A) :
    ∃ c' A', executeChainTxn c progId entrypoint (withdrawAccounts k owner) signers ix = c' ∧
      Paid c c' k owner A A' n.toNat 160 ∧ (outOf A').toNat = (outOf A).toNat + n.toNat ∧ IsVault c' progId k A' := by
  have S := h.setup V
  have L {i : Nat} (hi : i < 2) : i < (withdrawAccounts k owner).length := hi
  have f0 := S.facts 0 (L (by decide))
  have f1 := S.facts 1 (L (by decide))
  have e0 : S.slots.acct ⟨0, L (by decide)⟩ = A := (S.acct_eq ⟨0, L (by decide)⟩ k).trans (acctOrEmpty_eq V.here)
  let p := S.slots.slotPtr
  let m := S.slots.sPre
  have zA := V.size
  have l0 : m.readU64 (p 0 + ABI.accLamportsOffset) = A.lamports := f0.lamports.trans (by rw [e0])
  have l1 : m.readU64 (p 1 + ABI.accLamportsOffset) = (c.acctOrEmpty owner).lamports := f1.lamports
  have o1 : m.readU64 (p 0 + (ABI.accDataOffset + oOut)) = outOf A := by
    rw [dataW]; exact (f0.readU64 oOut (by rw [e0, zA]; decide)).trans (by rw [e0]; rfl)
  have len9 : (TxBuilderAuto.ixSlice S.slots).len = 9 := UInt64.toNat_inj.mp (S.ixLen.trans h.size)
  have i1 := (S.ixWord 1 (by rw [h.size]; decide)).trans h.amount
  have next := S.slots.nextCursor_at (i := 0) (L (by decide))
  obtain ⟨post, paid⟩ := pay_ok (m := m) (v := p 0) (to := p 1) (n := n) (off := oOut) (value := outOf A + n)
    (by rw [l0]; exact h.left) (by rw [l1]; exact h.room)
  have run : withdraw (p 0) S.slots.progIdPtr (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len m = .ok () post := by
    unfold withdraw
    refine andThen (require_succeeds _ _ _ (by rw [len9]; decide)) ?_
    refine andThen (requireVault_ok f0.marker (f0.owned (by rw [e0]; exact V.ours)) (f0.dataLen.trans (by rw [e0, zA]; rfl))
      (by rw [dataW]; exact (f0.readU8 0 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact V.used))) ?_
    refine andThen (TxForward.fwd_isWritable ..).run ?_
    refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f0.writable_ne (S.metaWritable ⟨0, L (by decide)⟩ rfl)))) ?_
    refine andThen next ?_
    refine andThen (requireKept_ok f1.marker ((f0.readPubkey oOwner (by rw [e0, zA]; decide)).trans
      ((by rw [e0]; exact h.itsOwner : _ = owner).trans f1.key.symm))) ?_
    refine andThen (TxForward.fwd_isSigner ..).run ?_
    refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f1.signer_ne h.signed))) ?_
    refine andThen (TxForward.fwd_isWritable ..).run ?_
    refine andThen (require_succeeds _ _ _ (bne_iff_ne.mpr (f1.writable_ne (S.metaWritable ⟨1, L (by decide)⟩ rfl)))) ?_
    refine andThen (a := n) (t := m) (congrArg (fun x => SvmStep.ok x m) i1) ?_
    refine andThen (a := outOf A) (t := m) (congrArg (fun x => SvmStep.ok x m) o1) ?_
    refine andThen (TxForward.fwd_checkedAdd64 _ _ _ h.count).run ?_
    exact paid
  have all : entrypoint ACC_MEM_LO m = .ok () post := by
    unfold entrypoint
    refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
    refine andThen (require_succeeds _ _ _ (by rw [len9]; decide)) ?_
    refine andThen (TxForward.fwd_loadU8 ..).run ?_
    rw [ite_eq_right (S.ixTag_ne 0 (by rw [h.size]; decide) h.opcode (by decide)),
      ite_eq_left (S.ixTag 0 (by rw [h.size]; decide) h.opcode)]
    refine andThen (require_succeeds _ _ _ rfl) ?_
    exact run
  have runs : executeChainTxn c progId entrypoint (withdrawAccounts k owner) signers ix = commitTx c (withdrawAccounts k owner) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (withdrawAccounts k owner) signers ix progId) = .ok () post := all
    simp only [run']
  obtain ⟨A', _, P, cnt⟩ := withdraw_core S.bounds S.slots (fun _ => rfl) (by simp [withdrawAccounts, h.apart]) (fun k' _ a ha => h.live k' a ha) (show 2 ≤ 2 by decide) rfl V run
  have amt : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = n := i1
  rw [amt, h.itsOwner] at P
  rw [amt] at cnt
  exact ⟨_, A', runs, P, cnt, P.after.1, P.after.2.1.trans V.ours, P.after.2.2, (P.same 0 (by decide) (Or.inl (by decide))).trans V.used⟩
end
end Vault
