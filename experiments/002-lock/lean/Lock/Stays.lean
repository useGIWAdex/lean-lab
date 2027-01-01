/- Before the date, no instruction of this program takes a coin out of the vault, whoever signs it. -/
import Lock.Bytes
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock
open Lock.Program
set_option maxHeartbeats 1000000

/-- Chain `c` has a lock at `k` that opens at `date`. `v` is its vault: a token account that belongs to
`authority` and that nobody else was allowed to spend from. -/
structure Locked (c : Chain) (progId k : Pubkey) (date : UInt64) (vault authority : Pubkey) (v : ChainAcct) : Prop where
  lock : ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = 112 ∧ byteArrayRead a.data 0 = 1 ∧
    byteArrayReadPubkey a.data 40 = vault ∧ byteArrayReadU64 a.data 104 = date
  coins : c.accts vault = some v ∧ v.data.size = 165
  owned : byteArrayReadPubkey v.data 32 = authority ∧ byteArrayReadU32 v.data 72 = 0

theorem stays_locked_here
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c')
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k vault authority : Pubkey} {date : UInt64} {v : ChainAcct} (L : Locked c progId k date vault authority v) (early : c.unixTimestamp < date)
    (hk : (metas[0]?).map TxAccMeta.key = some k) :
    ∃ date', date ≤ date' ∧ Locked c' progId k date' vault authority v := by
  by_cases changed : c' = c
  · exact ⟨date, UInt64.le_refl _, changed ▸ L⟩
  have L0 : 0 < metas.length := by
    cases metas with
    | nil => cases hk
    | cons => simp
  have k0 : (metas[0]'L0).key = k := by rw [List.getElem?_eq_getElem L0] at hk; exact Option.some.inj hk
  obtain ⟨A, hA, oA, zA, bA, vA, dA⟩ := L.lock
  subst k0
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  have I0 := b.slot_info (i := ⟨0, L0⟩) rfl
  have hA' : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq hA
  dsimp only at I0
  rw [hA'] at I0
  have mx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have bytes := I0.2.2.2.2.2.2.2.2.2
  have d0 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by have := I0.2.1; omega)
  have B0 : b.sPre.readU8 (b.slotPtr 0 + (ABI.accDataOffset + 0)) = 1 := by
    have := bytes 0 (by omega)
    rw [bA] at this; rw [← this, ← UInt64.add_assoc]; rfl
  have D : b.sPre.readU64 (b.slotPtr 0 + (ABI.accDataOffset + oDate)) = date := by
    have := word_of_bytes (m := b.sPre) (p := AccountView.dataPtr (b.slotPtr 0)) (d := A.data) (o := 104) (by omega) (by have := I0.2.1; omega) bytes
    rw [dA] at this
    rw [← this, ← UInt64.add_assoc]; rfl
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  have orig : entrypoint ACC_MEM_LO b.sPre = .ok () post := run
  svm_peel_prefix run with b
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 4) (body := create) hBranch
    unfold create at hBranch
    svm_peel_prefix hBranch with b
    svm_symexec hBranch 12
    exact absurd (B0.symm.trans hreq) (by decide)
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 7) (body := fun a0 pid _ _ => withdraw a0 pid) hBranch
    unfold withdraw requireLock requireOpen at hBranch
    svm_peel_prefix hBranch with b
    svm_symexec hBranch 25
    case side => have : b.sPre.stackSp = STACK_MEM_HI := rfl; rw [this]; decide
    exfalso
    rcases hclock_1 with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, _, now⟩
    · rw [h] at hreq_3; exact absurd hreq_3 (by decide)
    · rw [now, hs₁] at hreq_4
      have D' : b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 0 + (ABI.accDataOffset + oDate)) = date := D
      rw [D'] at hreq_4
      have t : (SymExec.withStackSp b.sPre a).unixTimestamp = c.unixTimestamp := rfl
      rw [t] at hreq_4
      have h1 := UInt64.lt_iff_toNat_lt.mp early
      have h2 := UInt64.le_iff_toNat_le.mp hreq_4
      omega
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 2) (body := extend) hBranch
    unfold extend requireLock requireKept at hBranch
    svm_peel_prefix hBranch with b
    svm_symexec hBranch
    let wire := ChainWireEnv.of_run b exec orig
    have D' : b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 0 + (ABI.accDataOffset + oDate)) = date := D
    rw [D'] at hreq_6
    have n0 : b.nonDup ⟨0, L0⟩ = true := rfl
    have o8 : oDate.toNat + (8 : UInt64).toNat = 112 := rfl
    have od : oDate.toNat = 104 := rfl
    have w0 : metaIsWritable metas (metas[0]'L0).key = true := I0.2.2.2.2.2.2.2.2.1.mp hreq_3
    have eff : CommitEffect wire [0] := CommitEffect.ofStepFrame (k := 0) <| (StepFrame.of_symexec hframe hstack).weaken fun x hx =>
      inDirtyDataSlots_of_field b (dirty := [0]) (i := ⟨0, L0⟩) (by simp) n0 (off := oDate) (size := 8) (by rw [hA', o8]; omega) x (by
        have : accPtr ACC_MEM_LO b.specs 0 + (ABI.accDataOffset + oDate) = b.dataPtr 0 + oDate := (UInt64.add_assoc ..).symm
        rw [this] at hx
        have N := I0.2.1
        have d0' : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := d0
        have t1 : (b.dataPtr 0 + oDate).toNat = (b.slotPtr 0).toNat + 192 := by rw [u64_add_toNat_noWrap (by omega), d0', od]
        have t8 : (8 : UInt64).toNat = 8 := rfl
        have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have := I0.1
        change inSpan (b.dataPtr 0 + oDate) 8 x
        refine WallOf.inSpan_of_wspan ⟨?_, ?_⟩ (Nat.le_refl _) hx <;> omega)
    have lamA : A.lamports ≠ 0 := live _ w0 A hA
    have rb := commit_mem_to_acct wire (j := ⟨0, L0⟩) eff n0 (Or.inl w0) (fun _ => by change (b.acct ⟨0, L0⟩).lamports ≠ 0; rw [hA']; exact lamA)
    have lk := commit_lookup_of_effect wire (j := ⟨0, L0⟩) eff n0 w0 (by change (b.acct ⟨0, L0⟩).lamports ≠ 0; rw [hA']; exact lamA)
    have de := rb.data_eq
    have oe := rb.owner_eq
    change _ = readByteArray post (b.dataPtr 0) (b.acct ⟨0, L0⟩).data.size at de
    change _ = (b.acct ⟨0, L0⟩).owner at oe
    rw [hA'] at de oe
    change c'.accts (metas[0]'L0).key = some (c'.acctOrEmpty (metas[0]'L0).key) at lk
    change (c'.acctOrEmpty (metas[0]'L0).key).data = _ at de
    change (c'.acctOrEmpty (metas[0]'L0).key).owner = _ at oe
    have same : ∀ i, i < 104 → byteArrayRead (c'.acctOrEmpty (metas[0]'L0).key).data i = byteArrayRead A.data i := by
      intro i hi
      rw [de, byteArrayRead_readByteArray _ _ _ _ (by omega), hs₁]
      have : accPtr ACC_MEM_LO b.specs 0 + (ABI.accDataOffset + oDate) = b.dataPtr 0 + oDate := (UInt64.add_assoc ..).symm
      have N := I0.2.1
      have d0' : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := d0
      have t1 : (b.dataPtr 0 + oDate).toNat = (b.slotPtr 0).toNat + 192 := by rw [u64_add_toNat_noWrap (by omega), d0', od]
      have t2 : (b.dataPtr 0 + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
        have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), d0', this]
      rw [this, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hIn => by
        unfold inSpan at hIn
        have : (8 : UInt64).toNat = 8 := rfl
        omega)]
      exact bytes i (by omega)
    have nv : vault ≠ (metas[0]'L0).key := by
      intro h; have := L.coins; rw [h, hA] at this; have e := Option.some.inj this.1; rw [← e] at this; omega
    have keepV : c'.accts vault = c.accts vault := commit_unchanged_other wire eff
      (CleanKey.of_key_ne fun i hi => by
        have : i = ⟨0, L0⟩ := Fin.ext (List.mem_singleton.mp hi)
        rw [this]; exact fun h => nv h.symm)
      (notNew_of_present L.coins.1) (fun w a ha => live vault w a ha)
    refine ⟨_, hreq_6, ⟨_, lk, oe.trans oA, by rw [de, readByteArray_size]; exact zA, (same 0 (by omega)).trans bA,
      (pubkey_same fun i _ _ => same i (by omega)).trans vA, ?_⟩, ⟨keepV.trans L.coins.1, L.coins.2⟩, L.owned⟩
    rw [de, byteArrayReadU64_readByteArray _ _ _ _ (by omega) (by have := I0.2.1; have d0' : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := d0; omega), hs₁,
      show accPtr ACC_MEM_LO b.specs 0 + (ABI.accDataOffset + oDate) = b.dataPtr 0 + UInt64.ofNat 104 from (UInt64.add_assoc ..).symm, readU64_writeU64_same']
  · cases hBranch
#print axioms stays_locked_here
end Lock
