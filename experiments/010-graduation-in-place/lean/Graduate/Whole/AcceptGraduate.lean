/- Nobody can hold the graduation back: at the right moment the program accepts it, whoever sends it. -/
import Graduate.Whole.Graduate
import Graduate.Whole.Accept
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.ConstructiveChainAuto
namespace Graduate.Whole
open Graduate.Program Graduate.Rules
set_option maxHeartbeats 2000000

/-- The one account that a graduation needs. -/
def graduateAccounts (k : Pubkey) : List TxAccMeta := [⟨k, true⟩]

/-- The instruction data that the client builds. -/
def graduateData : ByteArray := ⟨#[5]⟩

/-- **At the right moment graduation is accepted, whoever sends it.** `signers` is any list: nobody has to sign, except
the one who pays the network's own fee, which is outside this model. The chain really changes, and after it the account
shows the graduated state of the rules, with every lamport it had, and no other account is different. -/
theorem graduate_accepted {c : Chain} {progId k : Pubkey} (signers : List Pubkey) {rent : Nat} {s : State} (g : Good s)
    (sh : Shows c progId k rent s) (ready : Ready s) (live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0) :
    ∃ c' t, executeChainTxn c progId entrypoint (graduateAccounts k) signers graduateData = c' ∧ c' ≠ c ∧
      step s .graduate = some t ∧ t.pool = true ∧ Good t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
  obtain ⟨A, hA, oA, zA, bA, vS, vT, _⟩ := sh.curve
  have kA := acctOrEmpty_eq hA
  have size : graduateData.size = 1 := rfl
  have once : ((graduateAccounts k).map TxAccMeta.key).Nodup := by simp [graduateAccounts]
  have S : LocalTxSetup c (graduateAccounts k) signers graduateData progId :=
    ⟨fun m hm => by
      have : m = ⟨k, true⟩ := by simpa [graduateAccounts] using hm
      rw [this]; change (c.acctOrEmpty k).data.size ≤ _; rw [kA, zA]; decide,
      show 1 ≤ MAX_TX_ACCOUNTS by decide, by rw [size]; decide, once⟩
  have L : 0 < (graduateAccounts k).length := Nat.one_pos
  have f0 := S.facts 0 L
  have e0 : S.slots.acct ⟨0, L⟩ = A := (S.acct_eq ⟨0, L⟩ k).trans kA
  have sbyte : S.slots.sPre.readU8 (S.slots.slotPtr 0 + (ABI.accDataOffset + oStage)) = 1 := by
    rw [dataW]; exact (f0.readU8 oStage (by rw [e0, zA]; decide)).trans (by rw [e0]; exact (sh.stage _ hA).trans (by rw [ready.1]; rfl))
  have q1 : S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + oVSol)) = byteArrayReadU64 A.data 104 := by
    rw [dataW]; exact (f0.readU64 oVSol (by rw [e0, zA]; decide)).trans (by rw [e0]; rfl)
  have q2 : S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + oVTok)) = byteArrayReadU64 A.data 112 := by
    rw [dataW]; exact (f0.readU64 oVTok (by rw [e0, zA]; decide)).trans (by rw [e0]; rfl)
  have high := g.vTokHigh
  rw [ready.1] at high
  have price := (moment (vSol := byteArrayReadU64 A.data 104) (vTok := byteArrayReadU64 A.data 112) (by rw [vT]; exact high)).mpr
    (by rw [vS, vT]; exact ready.2)
  have op0 : byteArrayRead graduateData 0 = 5 := rfl
  have run : ∃ post, entrypoint ACC_MEM_LO S.slots.sPre = .ok () post := by
    have len1 : (TxBuilderAuto.ixSlice S.slots).len = 1 := UInt64.toNat_inj.mp (S.ixLen.trans size)
    have tag (w : UInt8) := S.ixTag_ne 0 (by decide) op0 (w := w)
    refine ⟨?post, ?h⟩
    case h =>
      unfold entrypoint
      refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
      refine andThen (require_succeeds _ _ _ (by rw [len1]; decide)) ?_
      refine andThen (TxForward.fwd_loadU8 ..).run ?_
      rw [ite_eq_right (tag 0 (by decide)), ite_eq_right (tag 1 (by decide)), ite_eq_right (tag 2 (by decide)),
        ite_eq_right (tag 3 (by decide)), ite_eq_right (tag 4 (by decide)), ite_eq_left (S.ixTag 0 (by decide) op0)]
      refine andThen (require_succeeds _ _ _ rfl) ?_
      refine andThen (requireCurve_ok f0.marker (f0.writable_ne (S.metaWritable ⟨0, L⟩ rfl))
        (f0.owned (by rw [e0]; exact oA)) (f0.dataLen.trans (by rw [e0, zA]; rfl))
        (by rw [dataW]; exact (f0.readU8 0 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact bA))) ?_
      unfold graduate
      refine andThen (a := S.slots.sPre.readU8 (S.slots.slotPtr 0 + (ABI.accDataOffset + oStage))) (t := S.slots.sPre) rfl ?_
      refine andThen (require_succeeds _ _ _ (beq_iff_eq.mpr sbyte)) ?_
      refine andThen (a := S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + oVSol))) (t := S.slots.sPre) rfl ?_
      refine andThen (a := S.slots.sPre.readU64 (S.slots.slotPtr 0 + (ABI.accDataOffset + oVTok))) (t := S.slots.sPre) rfl ?_
      refine andThen (require_succeeds _ _ _ (decide_eq_true (by rw [q1, q2]; exact price))) ?_
      rfl
  obtain ⟨post, run⟩ := run
  obtain ⟨t, st, sh', lam, rest⟩ := graduate_of_run S.bounds once (by decide) op0 run (fun k' _ a ha => live k' a ha) g rfl sh rfl
  have runs : executeChainTxn c progId entrypoint (graduateAccounts k) signers graduateData = commitTx c (graduateAccounts k) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (graduateAccounts k) signers graduateData progId) = .ok () post := run
    simp only [run']
  have p : t.pool = true := by rw [(graduate_eq st).2]
  refine ⟨_, t, runs, ?_, st, p, good_step g st, sh', lam, rest⟩
  intro same
  rw [same] at sh'
  have := (sh.stage _ hA).symm.trans (sh'.stage _ hA)
  rw [ready.1, p] at this
  exact absurd this (by decide)

end Graduate.Whole
