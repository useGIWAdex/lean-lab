/- The last step of every trade: what `watch` writes, and that it is `Mark.next` of the rules. -/
import Promises.Whole.Back
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 1000000

/-- The comparison is exact. -/
theorem less_eq (a b c d : UInt64) : less a b c d = decide (a.toNat * b.toNat < c.toNat * d.toNat) := by
  have h1 := Verify.DslArithU128.mulHi64_mul_exact a b
  have h2 := Verify.DslArithU128.mulHi64_mul_exact c d
  have l1 := (a * b).toNat_lt
  have l2 := (c * d).toNat_lt
  unfold less
  dsimp only
  rw [← h1, ← h2]
  generalize Verify.DslArithU128.mulHi64 a b = x at *
  generalize Verify.DslArithU128.mulHi64 c d = y at *
  generalize a * b = p at *
  generalize c * d = q at *
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  omega

/-- Asking for the time: the answer is the chain's, and only the stack is touched. -/
theorem clock_read {s s₁ s₂ : SvmState} {p rc : UInt64} (h₁ : stackAlloc 40 s = .ok p s₁) (h₂ : sysGetClock p s₁ = .ok rc s₂)
    (room : 40 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    rc = 0 ∧ s₂.readU64 (p + 32) = s.unixTimestamp ∧ (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = s.mem x) := by
  have hi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hi' : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  obtain ⟨hp, hs⟩ := (stackAlloc_ok_iff ..).mp h₁
  have pn : p.toNat = s.stackSp.toNat - 40 := by
    rw [hp, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 from by decide, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (40:UInt64).toNat = 40 := rfl; omega))]; rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have a8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by omega)
  have a32 : (p + 32).toNat = p.toNat + 32 := u64_add_toNat_noWrap (by omega)
  have ts : s₁.unixTimestamp = s.unixTimestamp := by rw [hs]
  have ms : s₁.mem = s.mem := by rw [hs]
  unfold sysGetClock at h₂
  split at h₂
  · rename_i z
    have := congrArg UInt64.toNat (eq_of_beq z)
    change _ = 0 at this
    omega
  · split at h₂
    · cases h₂
    · dsimp only at h₂
      cases h₂
      refine ⟨rfl, ?_, ?_⟩
      · rw [show ∀ w : SvmState, (w.writeU64 (p + 32) s₁.unixTimestamp).readU64 (p + 32) = s₁.unixTimestamp from fun _ => readU64_writeU64_same' .., ts]
      · intro x hx
        rw [out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega),
          out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), ms]

/-- The soft clock says what the chain says, and touches only the stack. -/
theorem softNow_ok {s t : SvmState} {v : UInt64} (run : softNow s = .ok v t) (room : 40 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    v.toNat = seen s.unixTimestamp ∧ (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold softNow at run
  obtain ⟨p, s₁, h₁, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, s₂, h₂, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨now, s₃, h₃, run⟩ := (bind_ok_iff ..).mp run
  cases h₃
  cases run
  obtain ⟨rfl, rd, mem⟩ := clock_read h₁ h₂ room top
  refine ⟨?_, mem⟩
  rw [rd]
  unfold seen
  by_cases d : s.unixTimestamp ≤ maxDate <;> simp [d]

/-- The strict clock: the chain's time, and it is a date. -/
theorem readNow_is {s t : SvmState} {v : UInt64} (run : readNow s = .ok v t) (room : 40 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    v = s.unixTimestamp ∧ v ≤ maxDate ∧ v.toNat = seen s.unixTimestamp ∧ (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold readNow at run
  obtain ⟨p, s₁, h₁, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, s₂, h₂, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨now, s₃, h₃, run⟩ := (bind_ok_iff ..).mp run
  cases h₃
  obtain ⟨d, run⟩ := SymExec.step_require run
  cases run
  obtain ⟨_, rd, mem⟩ := clock_read h₁ h₂ room top
  have d' := of_decide_eq_true d
  rw [rd] at d' ⊢
  exact ⟨rfl, d', by unfold seen; rw [ite_eq_left d'], mem⟩

/-- Asking for the time changes nothing but the stack. -/
structure Asked (s t : SvmState) : Prop where
  sp : t.stackSp.toNat + 40 = s.stackSp.toNat
  hand : t.cpiHandler = s.cpiHandler
  slots : t.callerSlots = s.callerSlots
  rights : t.callerSlotPrivileges = s.callerSlotPrivileges
  prog : t.callerProgramId = s.callerProgramId
  clock : t.unixTimestamp = s.unixTimestamp

theorem readNow_asks {s t : SvmState} {v : UInt64} (run : readNow s = .ok v t) (room : 40 < s.stackSp.toNat) : Asked s t := by
  unfold readNow at run
  obtain ⟨p, s₁, h₁, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, s₂, h₂, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨now, s₃, h₃, run⟩ := (bind_ok_iff ..).mp run
  cases h₃
  obtain ⟨_, run⟩ := SymExec.step_require run
  cases run
  obtain ⟨hp, hs⟩ := (stackAlloc_ok_iff ..).mp h₁
  have pn : p.toNat + 40 = s.stackSp.toNat := by
    have e : (40 : UInt64).toNat = 40 := rfl
    rw [hp, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 from by decide, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have same : t.stackSp = s₁.stackSp ∧ t.cpiHandler = s₁.cpiHandler ∧ t.callerSlots = s₁.callerSlots ∧
      t.callerSlotPrivileges = s₁.callerSlotPrivileges ∧ t.callerProgramId = s₁.callerProgramId ∧ t.unixTimestamp = s₁.unixTimestamp := by
    unfold sysGetClock at h₂
    repeat' split at h₂
    all_goals cases h₂
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hs] at same
  exact ⟨by rw [same.1]; exact pn, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1, same.2.2.2.2.2⟩

/-- The creator's payment passes `requireDay` only if the rules' condition holds. -/
theorem requireDay_ok {s t : SvmState} {a : AccountView} (run : requireDay a s = .ok () t) (room : 40 < s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    ∀ (m : Mark) (pool : Bool), (s.readU64 (AccountView.dataPtr a + 184)).toNat = (if m.on then 1 else 0) →
      (s.readU64 (AccountView.dataPtr a + 208)).toNat = m.since → s.readU8 (AccountView.dataPtr a + oStage) = stageByte pool →
      m.Pays pool (seen s.unixTimestamp) := by
  have assoc : ∀ o : UInt64, a + (ABI.accDataOffset + o) = AccountView.dataPtr a + o := fun o => (UInt64.add_assoc ..).symm
  unfold requireDay at run
  svm_symexec run 1
  rw [assoc] at run
  split at run
  · rename_i z
    cases run
    refine ⟨fun _ _ => rfl, fun m pool on _ _ yes => ?_⟩
    have := eq_of_beq z
    rw [show AccountView.dataPtr a + oPatient = AccountView.dataPtr a + 184 from rfl] at this
    rw [this, yes] at on
    exact absurd on (by decide)
  · unfold AccountView.readDataU8 AccountView.readDataU64 at run
    obtain ⟨_, _, h, run⟩ := (bind_ok_iff ..).mp run
    cases h
    obtain ⟨_, _, h, run⟩ := (bind_ok_iff ..).mp run
    cases h
    obtain ⟨c1, run⟩ := SymExec.step_require run
    obtain ⟨c2, run⟩ := SymExec.step_require run
    obtain ⟨now, s₁, hn, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, _, h3, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨c3, e3⟩ := (require_ok_iff ..).mp h3
    obtain ⟨c4, e4⟩ := (require_ok_iff ..).mp run
    obtain ⟨_, _, vn, mem⟩ := readNow_is hn room top
    subst e3 e4
    refine ⟨mem, fun m pool _ since stage _ => ?_⟩
    rw [assoc, stage] at c1
    rw [assoc] at c2
    rw [assoc] at c3 c4
    change (s.readU64 (AccountView.dataPtr a + 208) != 0) = true at c2
    change decide (now ≥ s.readU64 (AccountView.dataPtr a + 208)) = true at c3
    change decide (now - s.readU64 (AccountView.dataPtr a + 208) ≥ day) = true at c4
    have c3' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c3)
    have c4' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c4)
    rw [UInt64.toNat_sub_of_le _ _ (of_decide_eq_true c3), show day.toNat = DAY from rfl] at c4'
    rw [vn, since] at c3' c4'
    refine ⟨?_, ?_, by omega⟩
    · cases pool
      · exact absurd c1 (by decide)
      · rfl
    · intro z
      rw [z] at since
      rw [show s.readU64 (AccountView.dataPtr a + 208) = 0 from UInt64.toNat_inj.mp since] at c2
      exact absurd c2 (by decide)

/-- `watch` writes at most three words of the account, and they are the note of the rules. -/
theorem watch_ok {s t : SvmState} {a : AccountView} {o : Bool} (run : watch a o s = .ok () t) (room : 40 < s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (fit : a.toNat + 304 < 2 ^ 64) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < a.toNat + 280 ∨ a.toNat + 304 ≤ x.toNat) → t.mem x = s.mem x) ∧
    (∀ (m : Mark) (pool : Bool), (s.readU64 (AccountView.dataPtr a + 184)).toNat = (if m.on then 1 else 0) →
      (s.readU64 (AccountView.dataPtr a + 192)).toNat = m.topSol → (s.readU64 (AccountView.dataPtr a + 200)).toNat = m.topTok →
      (s.readU64 (AccountView.dataPtr a + 208)).toNat = m.since → s.readU8 (AccountView.dataPtr a + oStage) = stageByte pool →
      let n := m.next (o || !pool) pool (s.readU64 (AccountView.dataPtr a + 104)).toNat (s.readU64 (AccountView.dataPtr a + 112)).toNat (seen s.unixTimestamp)
      (t.readU64 (AccountView.dataPtr a + 192)).toNat = n.topSol ∧ (t.readU64 (AccountView.dataPtr a + 200)).toNat = n.topTok ∧
      (t.readU64 (AccountView.dataPtr a + 208)).toNat = n.since ∧ n.on = m.on) := by
  have dp : (AccountView.dataPtr a).toNat = a.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have assoc : ∀ o : UInt64, a + (ABI.accDataOffset + o) = AccountView.dataPtr a + o := fun o => (UInt64.add_assoc ..).symm
  generalize hP : AccountView.dataPtr a = P at *
  have p : ∀ (o : UInt64), o.toNat ≤ 216 → (P + o).toNat = P.toNat + o.toNat := fun o h => u64_add_toNat_noWrap (by omega)
  have p192 := p 192 (by decide); have p200 := p 200 (by decide); have p208 := p 208 (by decide)
  have e192 : (192 : UInt64).toNat = 192 := rfl
  have e200 : (200 : UInt64).toNat = 200 := rfl
  have e208 : (208 : UInt64).toNat = 208 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  unfold watch at run
  svm_symexec run
  rw [assoc] at run
  split at run
  · rename_i z
    cases run
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro m pool on m1 m2 m3 _
    have off : m.on = false := by
      have := eq_of_beq z
      rw [show P + oPatient = P + 184 from rfl] at this
      rw [this] at on
      cases h : m.on
      · rfl
      · rw [h] at on; exact absurd on (by decide)
    have : ∀ a b c d e, m.next a b c d e = m := fun a b c d e => by unfold Mark.next; rw [off]; rfl
    dsimp only
    rw [this]
    exact ⟨m1, m2, m3, rfl⟩
  · rename_i z
    unfold AccountView.readDataU8 AccountView.readDataU64 at run
    have run := run
    iterate 6 (obtain ⟨_, _, h, rest⟩ := (bind_ok_iff ..).mp run; clear run; cases h; have run := rest; clear rest)
    obtain ⟨now, s₁, hn, rest⟩ := (bind_ok_iff ..).mp run
    clear run
    obtain ⟨vn, mem⟩ := softNow_ok hn room top
    unfold AccountView.writeDataU64 at rest
    simp only [assoc, less_eq] at rest
    have q192 : P + oTopSol = P + 192 := rfl
    have q200 : P + oTopTok = P + 200 := rfl
    have q208 : P + oSince = P + 208 := rfl
    have q104 : P + oVSol = P + 104 := rfl
    have q112 : P + oVTok = P + 112 := rfl
    rw [q192, q200, q208, q104, q112] at rest
    have three : ∀ A B C : UInt64, ((do rawStoreU64 (P + 192) A; rawStoreU64 (P + 200) B; rawStoreU64 (P + 208) C) : SolanaM Unit) s₁ = .ok () t →
        t.readU64 (P + 192) = A ∧ t.readU64 (P + 200) = B ∧ t.readU64 (P + 208) = C ∧
        ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < a.toNat + 280 ∨ a.toNat + 304 ≤ x.toNat) → t.mem x = s.mem x := by
      intro A B C h
      cases h
      refine ⟨?_, ?_, readU64_writeU64_same' .., fun x hx away => ?_⟩
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
          readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), readU64_writeU64_same']
      · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), readU64_writeU64_same']
      · rw [out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega)]
        exact mem x hx
    obtain ⟨w1, w2, w3, far⟩ := three _ _ _ rest
    refine ⟨far, ?_⟩
    intro m pool on m1 m2 m3 st
    have yes : m.on = true := by
      cases h : m.on
      · rw [h] at on
        exact absurd (by rw [show s.readU64 (P + oPatient) = 0 from UInt64.toNat_inj.mp on]; rfl) z
      · rfl
    dsimp only
    rw [w1, w2, w3, st]
    obtain ⟨mo, ms, mt, mi⟩ := m
    dsimp only at yes m1 m2 m3 ⊢
    subst yes m1 m2 m3
    unfold Mark.next Mark.Below
    rw [ite_eq_left rfl, ← vn]
    dsimp only
    generalize s.readU64 (P + 104) = v
    generalize s.readU64 (P + 112) = k
    generalize s.readU64 (P + 192) = ts
    generalize s.readU64 (P + 200) = tk
    generalize s.readU64 (P + 208) = si
    have zero : (si == 0) = decide (si.toNat = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
    rw [zero]
    by_cases low : v.toNat * tk.toNat < ts.toNat * k.toNat <;> by_cases n : si.toNat = 0 <;> cases o <;> cases pool <;>
      simp [low, n, stageByte]

/-- From the memory to the chain: if the account noted `m` before, it notes the next note after. `s` is the memory before
`watch`, `d` the data of the account before the instruction, `d'` after it. -/
theorem marks_next {s t : SvmState} {a : AccountView} {o pool : Bool} {d d' : ByteArray} {m : Mark} {v k now : Nat}
    (run : watch a o s = .ok () t) (room : 40 < s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (fit : a.toNat + 304 < 2 ^ 64)
    (old : ∀ i, 184 ≤ i → i + 8 ≤ 216 → s.readU64 (AccountView.dataPtr a + UInt64.ofNat i) = byteArrayReadU64 d i)
    (new : ∀ i, 184 ≤ i → i + 8 ≤ 216 → byteArrayReadU64 d' i = t.readU64 (AccountView.dataPtr a + UInt64.ofNat i))
    (same : byteArrayReadU64 d' 184 = byteArrayReadU64 d 184)
    (stage : s.readU8 (AccountView.dataPtr a + oStage) = stageByte pool) (hv : (s.readU64 (AccountView.dataPtr a + 104)).toNat = v)
    (hk : (s.readU64 (AccountView.dataPtr a + 112)).toNat = k) (clock : seen s.unixTimestamp = now) (M : Marks d m) :
    Marks d' (m.next (o || !pool) pool v k now) := by
  have f := (watch_ok run room top fit).2 m pool ((congrArg UInt64.toNat (old 184 (by omega) (by omega))).trans M.on)
    ((congrArg UInt64.toNat (old 192 (by omega) (by omega))).trans M.topSol) ((congrArg UInt64.toNat (old 200 (by omega) (by omega))).trans M.topTok)
    ((congrArg UInt64.toNat (old 208 (by omega) (by omega))).trans M.since) stage
  rw [hv, hk, clock] at f
  obtain ⟨a1, a2, a3, a4⟩ := f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [same, a4]; exact M.on
  · rw [new 192 (by omega) (by omega)]; exact a1
  · rw [new 200 (by omega) (by omega)]; exact a2
  · rw [new 208 (by omega) (by omega)]; exact a3
end Promises.Whole
