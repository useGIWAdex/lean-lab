/- The small steps of a withdrawal, the other way round: when each of them succeeds. Most are from experiment 002;
`derive_runs` is from experiment 001. -/
import Lock15.Whole
import LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM LeanSVM.CPI LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveAuto
  LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

/-- One step that succeeds, and then the rest. -/
theorem andThen {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t u : SvmState} {a : α} {r : β}
    (h : m s = .ok a t) (next : f a t = .ok r u) : (m >>= f) s = .ok r u := (bind_ok_iff ..).mpr ⟨a, t, h, next⟩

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

/-- The network derives the address for the three seeds that the program wrote into `buf` ("lock", the lock account,
the bump), when that address is off the curve, and changes nothing outside the program's own stack. `s₉` is the memory after
the program has written the seeds. -/
theorem derive_runs {s s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : SvmState} {buf key prog : UInt64} {bump : UInt8} {k progId authority : Pubkey}
    (pos : 0 < buf.toNat) (even : buf.toNat % 8 = 0) (low : buf.toNat + 88 ≤ ACC_MEM_LO.toNat)
    (k₁ : ACC_MEM_LO.toNat ≤ key.toNat) (k₂ : key.toNat + 32 < 2 ^ 64) (p₁ : ACC_MEM_LO.toNat ≤ prog.toNat) (p₂ : prog.toNat + 32 < 2 ^ 64)
    (h₂ : s₂ = s.writeU32 (buf + 0) tag) (h₃ : s₃ = s₂.writeU8 (buf + 4) bump) (h₄ : s₄ = s₃.writeU64 (buf + 8) buf)
    (h₅ : s₅ = s₄.writeU64 (buf + 16) 4) (h₆ : s₆ = s₅.writeU64 (buf + 24) key) (h₇ : s₇ = s₆.writeU64 (buf + 32) 32)
    (h₈ : s₈ = s₇.writeU64 (buf + 40) (buf + 4)) (h₉ : s₉ = s₈.writeU64 (buf + 48) 1)
    (isKey : readPubkey s key = k) (isProg : readPubkey s prog = progId)
    (derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority)
    (off : ConcreteIsOffCurvePda authority) :
    ∃ u, createProgramAddress (buf + 8) 3 prog (buf + 56) s₉ = .ok 0 u ∧ readPubkey u (buf + 56) = authority ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := by
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have at_ : ∀ o : UInt64, o.toNat ≤ 88 → (buf + o).toNat = buf.toNat + o.toNat := fun o h => u64_add_toNat_noWrap (by omega)
  let t := (s₉.writeU64 (buf + 56) (buf + 8)).writeU64 (buf + 64) 3
  have M : SplTokenSpecs.mirrorWritePdaSigner3 buf tag key bump s = .ok (buf + 56) t := by
    unfold SplTokenSpecs.mirrorWritePdaSigner3 storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, UInt64.add_zero, u64_add_assoc,
      show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl, show (8 : UInt64) + 24 = 32 from rfl,
      show (8 : UInt64) + 32 = 40 from rfl, show (8 : UInt64) + 40 = 48 from rfl, show (56 : UInt64) + 8 = 64 from rfl]
    rw [UInt64.add_zero] at h₂
    simp only [t, h₉, h₈, h₇, h₆, h₅, h₄, h₃, h₂]
  obtain ⟨_, _, _, _, _, _, ⟨r0, r4, r8, r16, r24, r32, r40, r48, _⟩, out⟩ := SplTokenSpecs.mirrorWritePdaSigner3_ok_spec buf tag key bump s t (buf + 56) (by omega) M
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have a56 := at_ 56 (by decide)
  have a64 := at_ 64 (by decide)
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have tm : ∀ x : UInt64, x.toNat < buf.toNat + 56 ∨ buf.toNat + 72 ≤ x.toNat → t.mem x = s₉.mem x := fun x hx => by
    show ((s₉.writeU64 (buf + 56) (buf + 8)).writeU64 (buf + 64) 3).mem x = _
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega), mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; omega)]
  have w : ∀ o : UInt64, o.toNat + 8 ≤ 56 → s₉.readU64 (buf + o) = t.readU64 (buf + o) := fun o h =>
    (word_same (by rw [at_ _ (by omega)]; omega) fun x _ x2 => tm x (by rw [at_ _ (by omega)] at x2; omega)).symm
  have far : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = s.mem x := fun x hx => by
    rw [← tm x (by omega)]; exact out x (by unfold inSpanNat; omega)
  have pk : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 → readPubkey s₉ p = readPubkey s p := fun p lo hi =>
    readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact far x (by omega)
  have wd : ∀ o v : UInt64, o.toNat + 8 ≤ 56 → t.readU64 (buf + o) = v → memReadU64 s₉.mem (buf + o) = v := fun o v h e => (w o h).trans e
  have hTag : memReadU32 s₉.mem buf = tag := by
    have e : t.readU32 buf = s₉.readU32 buf := readU32_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact tm x (by omega)
    exact e.symm.trans r0
  have hBump : s₉.mem (buf + 4) = bump := by rw [← tm _ (by rw [at_ _ (by decide)]; omega)]; exact r4
  have ne : ∀ c : UInt64, c.toNat ≤ 88 → (buf + c == 0) = false := fun c hc => beq_false_of_ne fun h => by
    have := congrArg UInt64.toNat h; rw [at_ c hc] at this; change _ = 0 at this; omega
  have nb : (buf == 0) = false := beq_false_of_ne fun h => by have := congrArg UInt64.toNat h; change buf.toNat = 0 at this; omega
  have big : 0 < ACC_MEM_LO.toNat := by decide
  have nk : (key == 0) = false := beq_false_of_ne fun h => by have := congrArg UInt64.toNat h; change key.toNat = 0 at this; omega
  have hDec : decodeSignerSeedGroup s₉.mem (buf + 8) 3 =
      some (memReadBytes s₉.mem buf 4 ++ (memReadBytes s₉.mem key 32 ++ memReadBytes s₉.mem (buf + 4) 1)) := by
    simp only [decodeSignerSeedGroup, u64_add_assoc,
      show (8 : UInt64) + 8 = 16 from rfl, show (8 : UInt64) + 16 = 24 from rfl, show (16 : UInt64) + 8 = 24 from rfl, show (16 : UInt64) + 16 = 32 from rfl,
      show (24 : UInt64) + 8 = 32 from rfl, show (40 : UInt64) + 8 = 48 from rfl, show (24 : UInt64) + 16 = 40 from rfl, show (24 : UInt64) + 24 = 48 from rfl,
      show (8 : UInt64) + 24 = 32 from rfl, show (8 : UInt64) + 32 = 40 from rfl, show (32 : UInt64) + 8 = 40 from rfl, show (16 : UInt64) + 24 = 40 from rfl, show (8 : UInt64) + 40 = 48 from rfl,
      wd 8 _ (by decide) r8, wd 16 _ (by decide) r16, wd 24 _ (by decide) r24, wd 32 _ (by decide) r32, wd 40 _ (by decide) r40, wd 48 _ (by decide) r48,
      show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide, show ((4 : UInt64) != 0) = true by decide,
      show ((32 : UInt64) != 0) = true by decide, show ((1 : UInt64) != 0) = true by decide,
      nb, nk, ne 4 (by decide), Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
  let digest := Sha256.hash (memReadBytes s₉.mem buf 4 ++ (memReadBytes s₉.mem key 32 ++ memReadBytes s₉.mem (buf + 4) 1) ++ s₉.readBytes prog 32 ++ pdaMarkerBytes)
  have same : digest = pubkeyToBytes authority := by
    rw [← derived, ← isKey, ← isProg]
    unfold pdaDerive pda3SeedsBytes
    simp only [digest]
    rw [readBytes_mem, memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hTag, pk key k₁ k₂, pk prog p₁ p₂,
      show memReadBytes s₉.mem (buf + 4) 1 = [s₉.mem (buf + 4)] from rfl, hBump]
    simp only [List.append_assoc]
  have len : digest.length = 32 := Sha256.hash_length _
  have offB : LeanSVM.Ed25519.isOffCurveBytes digest = true := by rw [same]; exact (concreteIsOffCurvePda_iff_isOffCurveBytes authority).mp off
  have np : (prog == 0) = false := beq_false_of_ne fun h => by have := congrArg UInt64.toNat h; change prog.toNat = 0 at this; omega
  have a8 : (buf + 8).toNat = buf.toNat + 8 := at_ 8 (by decide)
  refine ⟨s₉.writeBytes (buf + 56) digest, ?_, ?_, fun x hx => ?_⟩
  · unfold LeanSVM.createProgramAddress sysCreateProgramAddress
    rw [show (3 : UInt64).toNat = 3 from rfl, hDec]
    have g1 : (prog == 0 || decide ((3 : UInt64) > MAX_PDA_SEEDS) || ((3 : UInt64) != 0 && buf + 8 == 0)) = false := by
      rw [np, ne 8 (by decide)]; decide
    have g2 : ((3 : UInt64) != 0 && (buf + 8).toNat % 8 != 0) = false := by
      rw [a8, show (buf.toNat + 8) % 8 = 0 by omega]; decide
    rw [g1, g2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (if LeanSVM.Ed25519.isOffCurveBytes digest then if buf + 56 == 0 then _ else SvmStep.ok 0 (s₉.writeBytes (buf + 56) digest) else _) = _
    rw [offB, ne 56 (by decide)]
    rfl
  · apply pubkeyToBytes_injective
    have R := SvmState.readBytes_writeBytes_same s₉ (buf + 56) digest (by omega)
    rw [len] at R
    rw [← memReadBytes_32_eq_pubkeyToBytes _ (buf + 56), ← readBytes_mem, R, same]
  · rw [SvmState.writeBytes_mem_outside s₉ (buf + 56) digest x (by omega) (by omega)]
    exact far x hx


theorem requireTokenProgram_ok {m : SvmState} {p : Ptr} (h : TokenProgram (readPubkey m p)) : requireTokenProgram p m = .ok () m := by
  unfold requireTokenProgram
  refine andThen (a := m.readU64 (p + 0)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p + 8)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p + 16)) (t := m) rfl ?_
  refine andThen (a := m.readU64 (p + 24)) (t := m) rfl ?_
  refine require_succeeds _ _ _ ?_
  rcases h with h | h
  all_goals
    unfold readPubkey at h
    injection h with a b c d
    rw [UInt64.add_zero, a, b, c, d]
    decide

theorem requireVaultOf_ok {l v p : Ptr} {bump : UInt8} {s : SvmState} {k progId authority : Pubkey}
    (room : 88 < s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (even : s.stackSp.toNat % 8 = 0)
    (k₁ : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr l).toNat) (k₂ : (AccountView.keyPtr l).toNat + 32 < 2 ^ 64)
    (p₁ : ACC_MEM_LO.toNat ≤ p.toNat) (p₂ : p.toNat + 32 < 2 ^ 64)
    (v₁ : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr v + 32).toNat) (v₂ : (AccountView.dataPtr v + 32).toNat + 32 < 2 ^ 64)
    (isKey : readPubkey s (AccountView.keyPtr l) = k) (isProg : readPubkey s p = progId)
    (isAuth : readPubkey s (AccountView.dataPtr v + 32) = authority)
    (derived : pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes authority)
    (off : ConcreteIsOffCurvePda authority) :
    ∃ u, requireVaultOf l v p bump s = .ok () u ∧ OnStack s u 88 := by
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have top : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have buf : (s.stackSp - 88).toNat = s.stackSp.toNat - 88 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  obtain ⟨u, hu, out, far⟩ := derive_runs (s := { s with stackSp := s.stackSp - 88 }) (buf := s.stackSp - 88) (key := AccountView.keyPtr l)
    (prog := p) (bump := bump) (by omega) (by omega) (by omega) k₁ k₂ p₁ p₂ rfl rfl rfl rfl rfl rfl rfl rfl isKey isProg derived off
  have run : requireVaultOf l v p bump s = .ok () u := by
    unfold requireVaultOf
    refine andThen ((stackAlloc_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen rfl ?_
    refine andThen hu ?_
    refine andThen (require_succeeds _ _ _ rfl) ?_
    refine andThen (TxForward.fwd_pubkeyEq_true _ _ _ ?_).run ?_
    · show readPubkey u (AccountView.dataPtr v + 32) = readPubkey u (s.stackSp - 88 + 56)
      rw [out, ← isAuth]
      exact address_same (by omega) fun x _ _ => far x (by omega)
    · exact require_succeeds _ _ _ rfl
  exact ⟨u, run, (requireVaultOf_run room low k₁ k₂ p₁ p₂ v₁ v₂ run).2⟩
end Lock15
