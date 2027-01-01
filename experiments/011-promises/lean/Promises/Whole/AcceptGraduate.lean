/- Nobody can hold the graduation back: at the right moment the program accepts it, whoever sends it. -/
import Promises.Whole.Graduate
import Promises.Whole.Accept
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.ConstructiveChainAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-- The one account that a graduation needs. -/
def graduateAccounts (k : Pubkey) : List TxAccMeta := [⟨k, true⟩]

/-- The instruction data that the client builds. -/
def graduateData : ByteArray := ⟨#[5]⟩

/-- `graduate` ends well at the right moment, for both kinds of coins that grow. -/
theorem graduate_answers {m : SvmState} {a : AccountView} {s : State} (g : Good s) (ready : Ready s) (room : MathSpecs.StackRoom m 8)
    (hS : m.readU8 (a + (ABI.accDataOffset + oStage)) = stageByte s.pool) (hG : m.readU8 (a + (ABI.accDataOffset + oGraduates)) = gradByte s.cfg.graduates)
    (hv : (m.readU64 (a + (ABI.accDataOffset + oV0))).toNat = s.cfg.v0) (hs : (m.readU64 (a + (ABI.accDataOffset + oVSol))).toNat = s.vSol)
    (ht : (m.readU64 (a + (ABI.accDataOffset + oVTok))).toNat = s.vTok) :
    ∃ t, graduate a m = .ok () t := by
  have one : (m.readU8 (a + (ABI.accDataOffset + oStage)) == 1) = true := by rw [hS, ready.1]; rfl
  unfold graduate
  refine andSome (a := m.readU8 (a + (ABI.accDataOffset + oStage))) (t := m) rfl ?_
  refine andSome (require_succeeds _ _ _ one) ?_
  refine andSome (a := m.readU8 (a + (ABI.accDataOffset + oGraduates))) (t := m) rfl ?_
  rcases ready.2 with ⟨w, price⟩ | ⟨w, full⟩
  · rw [hG, w]
    rw [ite_eq_right (by decide)]
    have hi := g.vTokHigh
    have v1 := g.ok.v0High
    have hS' : SUPPLY = 1000000000000000 := rfl
    have hG' : GAP = 73000000000000 := rfl
    have gl := gapTok_le s.cfg.graduates s.pool
    have eG : gapCoins.toNat = GAP := by decide
    have q : MathSpecs.floorMulDiv (m.readU64 (a + (ABI.accDataOffset + oV0))).toNat (m.readU64 (a + (ABI.accDataOffset + oVTok))).toNat gapCoins.toNat =
        s.cfg.v0 * s.vTok / GAP := by unfold MathSpecs.floorMulDiv; rw [hv, ht, eG]
    have lt : s.cfg.v0 * s.vTok / GAP < s.vSol := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm s.vSol]; exact price)
    have big := (m.readU64 (a + (ABI.accDataOffset + oVSol))).toNat_lt
    obtain ⟨x, m₁, hx, val, _⟩ := TxForward.fwd_mulDiv64 (m.readU64 (a + (ABI.accDataOffset + oV0))) (m.readU64 (a + (ABI.accDataOffset + oVTok))) gapCoins m
      (by decide) (by rw [q]; omega) room
    have same : m₁ = m := ((Math.mulDiv64_ok_iff ..).mp hx.run).2.2
    subst same
    refine andSome (require_succeeds _ _ _ (by decide)) ?_
    refine andSome (a := m₁.readU64 (a + (ABI.accDataOffset + oV0))) (t := m₁) rfl ?_
    refine andSome (a := m₁.readU64 (a + (ABI.accDataOffset + oVSol))) (t := m₁) rfl ?_
    refine andSome (a := m₁.readU64 (a + (ABI.accDataOffset + oVTok))) (t := m₁) rfl ?_
    refine andSome hx.run ?_
    refine andSome (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by rw [val, q, hs]; exact lt)))) ?_
    exact ⟨_, rfl⟩
  · rw [hG, w]
    rw [ite_eq_left (by decide)]
    refine andSome (a := m.readU64 (a + (ABI.accDataOffset + oVTok))) (t := m) rfl ?_
    refine andSome (require_succeeds _ _ _ (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [ht, full]; decide)))) ?_
    exact ⟨_, rfl⟩

/-- **At the right moment graduation is accepted, whoever sends it.** `signers` is any list: nobody has to sign, except
the one who pays the network's own fee, which is outside this model. The chain really changes, and after it the account
shows the graduated state of the rules, with every lamport it had, and no other account is different. -/
theorem graduate_accepted {c : Chain} {progId k : Pubkey} (signers : List Pubkey) {rent : Nat} {s : State} (g : Good s)
    (sh : Shows c progId k rent s) (ready : Ready s) (live : ∀ k' a, c.accts k' = some a → a.lamports ≠ 0) :
    ∃ c' t, executeChainTxn c progId entrypoint (graduateAccounts k) signers graduateData = c' ∧ c' ≠ c ∧
      step s .graduate = some t ∧ t.pool = true ∧ Good t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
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
  have M := sh.more _ hA
  let m := S.slots.sPre
  let a := S.slots.slotPtr 0
  have r1 (o : UInt64) (fit : o.toNat + 1 ≤ 216) : m.readU8 (a + (ABI.accDataOffset + o)) = byteArrayRead A.data o.toNat := by
    rw [dataW]; exact (f0.readU8 o (by rw [e0, zA]; exact fit)).trans (by rw [e0])
  have r8 (o : UInt64) (fit : o.toNat + 8 ≤ 216) : m.readU64 (a + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := by
    rw [dataW]; exact (f0.readU64 o (by rw [e0, zA]; exact fit)).trans (by rw [e0])
  have qS := (r1 oStage (by decide)).trans M.stage
  have qG := (r1 oGraduates (by decide)).trans M.graduates
  have qV := (congrArg UInt64.toNat (r8 oV0 (by decide))).trans M.v0
  have q1 := (congrArg UInt64.toNat (r8 oVSol (by decide))).trans vS
  have q2 := (congrArg UInt64.toNat (r8 oVTok (by decide))).trans vT
  have room8 : MathSpecs.StackRoom m 8 := S.room (by decide)
  have fit : a.toNat + 304 < 2 ^ 64 := by
    have := f0.fits
    rw [e0, zA] at this
    change (S.slots.slotPtr 0).toNat + _ < _
    have : (S.slots.slotPtr 0).toNat + 88 + 216 + _ < _ := this
    omega
  obtain ⟨t₁, g₁⟩ := graduate_answers (a := a) g ready room8 qS qG qV q1 q2
  have sp := (graduate_mem g g₁ fit room8.1 (by rw [← dataW]; exact qS) (by rw [← dataW]; exact qG) (by rw [← dataW]; exact qV)
    (by rw [← dataW]; exact q1) (by rw [← dataW]; exact q2)).2.1
  have sp' : t₁.stackSp = STACK_MEM_HI := sp
  obtain ⟨post, last⟩ := watch_answers (s := t₁) a true ⟨by rw [sp']; decide, by rw [sp']; exact Nat.le_refl _, by rw [sp']; decide⟩
  have op0 : byteArrayRead graduateData 0 = 5 := rfl
  have run : ∃ post, entrypoint ACC_MEM_LO S.slots.sPre = .ok () post := by
    have len1 : (TxBuilderAuto.ixSlice S.slots).len = 1 := UInt64.toNat_inj.mp (S.ixLen.trans size)
    have tag (w : UInt8) := S.ixTag_ne 0 (by decide) op0 (w := w)
    refine ⟨post, ?_⟩
    · unfold entrypoint
      refine andThen (TxForward.fwd_parseIxOnly S.slots).run ?_
      refine andThen (require_succeeds _ _ _ (by rw [len1]; decide)) ?_
      refine andThen (TxForward.fwd_loadU8 ..).run ?_
      rw [ite_eq_right (tag 0 (by decide)), ite_eq_right (tag 1 (by decide)), ite_eq_right (tag 2 (by decide)),
        ite_eq_right (tag 3 (by decide)), ite_eq_right (tag 4 (by decide)), ite_eq_left (S.ixTag 0 (by decide) op0)]
      refine andThen (require_succeeds _ _ _ rfl) ?_
      refine andThen (requireCurve_ok f0.marker (f0.writable_ne (S.metaWritable ⟨0, L⟩ rfl))
        (f0.owned (by rw [e0]; exact oA)) (f0.dataLen.trans (by rw [e0, zA]; rfl))
        (by rw [dataW]; exact (f0.readU8 0 (by rw [e0, zA]; decide)).trans (by rw [e0]; exact bA))) ?_
      exact andThen g₁ last
  obtain ⟨post, run⟩ := run
  obtain ⟨t, st, sh', lam, rest, notes⟩ := graduate_of_run S.bounds once (by decide) op0 run (fun k' _ a ha => live k' a ha) g rfl sh rfl
  have runs : executeChainTxn c progId entrypoint (graduateAccounts k) signers graduateData = commitTx c (graduateAccounts k) signers post := by
    unfold executeChainTxn
    have run' : entrypoint ACC_MEM_LO (serializeTx c (graduateAccounts k) signers graduateData progId) = .ok () post := run
    simp only [run']
  have p : t.pool = true := by rw [(graduate_eq st).2]
  refine ⟨_, t, runs, ?_, st, p, good_step g st, sh', lam, rest, notes⟩
  intro same
  rw [same] at sh'
  have := (sh.more _ hA).stage.symm.trans (sh'.more _ hA).stage
  rw [ready.1, p] at this
  exact absurd this (by decide)

end Promises.Whole
