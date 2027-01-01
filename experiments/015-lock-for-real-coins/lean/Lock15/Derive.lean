/- The address that the program computes for the vault is the one derived from "lock", the lock account and the bump, and
the check of it (`requireVaultOf`) changes only the stack. -/
import Lock15.Back
set_option linter.unusedSimpArgs false
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000

theorem readBytes_mem (s : SvmState) : ∀ (n : Nat) (p : UInt64), s.readBytes p n = memReadBytes s.mem p n
  | 0, _ => rfl
  | n + 1, p => by unfold SvmState.readBytes memReadBytes; rw [readBytes_mem s n (p + 1)]; rfl

/-- `s₉` is the memory after the program has written the three seeds (and their places) into `buf`. -/
theorem derives {s s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ u : SvmState} {buf key prog rc : UInt64} {bump : UInt8}
    (pos : 0 < buf.toNat) (low : buf.toNat + 88 ≤ ACC_MEM_LO.toNat)
    (k₁ : ACC_MEM_LO.toNat ≤ key.toNat) (k₂ : key.toNat + 32 < 2 ^ 64) (p₁ : ACC_MEM_LO.toNat ≤ prog.toNat) (p₂ : prog.toNat + 32 < 2 ^ 64)
    (h₂ : s₂ = s.writeU32 (buf + 0) tag) (h₃ : s₃ = s₂.writeU8 (buf + 4) bump) (h₄ : s₄ = s₃.writeU64 (buf + 8) buf)
    (h₅ : s₅ = s₄.writeU64 (buf + 16) 4) (h₆ : s₆ = s₅.writeU64 (buf + 24) key) (h₇ : s₇ = s₆.writeU64 (buf + 32) 32)
    (h₈ : s₈ = s₇.writeU64 (buf + 40) (buf + 4)) (h₉ : s₉ = s₈.writeU64 (buf + 48) 1)
    (run : createProgramAddress (buf + 8) 3 prog (buf + 56) s₉ = .ok rc u) (good : rc = 0) :
    pdaDerive (pda3SeedsBytes tag (readPubkey s key) bump) (pubkeyToBytes (readPubkey s prog)) = pubkeyToBytes (readPubkey u (buf + 56)) := by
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
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at run
  split at run
  · cases run
  split at run
  · cases run
  rw [show (3 : UInt64).toNat = 3 from rfl, hDec] at run
  dsimp only at run
  split at run
  · split at run
    · cases run
    · obtain ⟨_, rfl⟩ := SvmStep.ok.inj run
      rw [← memReadBytes_32_eq_pubkeyToBytes _ (buf + 56), ← readBytes_mem]
      have R := SvmState.readBytes_writeBytes_same s₉ (buf + 56)
        (Sha256.hash (memReadBytes s₉.mem buf 4 ++ (memReadBytes s₉.mem key 32 ++ memReadBytes s₉.mem (buf + 4) 1) ++ s₉.readBytes prog 32 ++ pdaMarkerBytes))
        (by rw [Sha256.hash_length]; omega)
      rw [Sha256.hash_length] at R
      rw [R]
      unfold pdaDerive pda3SeedsBytes
      rw [readBytes_mem, memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes, memReadBytes_32_eq_pubkeyToBytes, hTag, pk key k₁ k₂, pk prog p₁ p₂,
        show memReadBytes s₉.mem (buf + 4) 1 = [s₉.mem (buf + 4)] from rfl, hBump]
      simp only [List.append_assoc]
  · obtain ⟨h, _⟩ := SvmStep.ok.inj run
    rw [good] at h; exact absurd h (by decide)

theorem writeBytes_mem_only : ∀ (l : List UInt8) (s : SvmState) (p : UInt64), s.writeBytes p l = { s with mem := (s.writeBytes p l).mem }
  | [], _, _ => rfl
  | b :: l, s, p => by
    have h := writeBytes_mem_only l (s.writeU8 p b) (p + 1)
    exact h

theorem create_sp {a b c d rc : UInt64} {s u : SvmState} (h : createProgramAddress a b c d s = .ok rc u) :
    u = { s with mem := u.mem } := by
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · obtain ⟨-, e⟩ := SvmStep.ok.inj h
      rw [← e]; exact writeBytes_mem_only _ _ _
  · obtain ⟨-, e⟩ := SvmStep.ok.inj h
    rw [← e]

/-- Only the stack changed: `n` bytes of it were taken, and nothing above it was written. -/
structure OnStack (s t : SvmState) (n : Nat) : Prop where
  state : t = { s with mem := t.mem, stackSp := t.stackSp }
  mem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x
  sp : t.stackSp.toNat = s.stackSp.toNat - n

theorem requireVaultOf_run {l v p : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 88 < s.stackSp.toNat) (low : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (k₁ : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr l).toNat) (k₂ : (AccountView.keyPtr l).toNat + 32 < 2 ^ 64)
    (p₁ : ACC_MEM_LO.toNat ≤ p.toNat) (p₂ : p.toNat + 32 < 2 ^ 64)
    (v₁ : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr v + 32).toNat) (v₂ : (AccountView.dataPtr v + 32).toNat + 32 < 2 ^ 64)
    (h : requireVaultOf l v p bump s = .ok () t) :
    pdaDerive (pda3SeedsBytes tag (readPubkey s (AccountView.keyPtr l)) bump) (pubkeyToBytes (readPubkey s p)) =
      pubkeyToBytes (readPubkey s (AccountView.dataPtr v + 32)) ∧ OnStack s t 88 := by
  unfold requireVaultOf at h
  have e88 : (88 : UInt64).toNat = 88 := rfl
  have top : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have tip : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have sp : 88 ≤ s.stackSp.toNat := by omega
  svm_symexec h
  obtain ⟨rc, u, hc, h⟩ := (bind_ok_iff ..).mp h
  have b0 (o : UInt64) (ho : o.toNat ≤ 88) : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have b56 := b0 56 (by decide)
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have keep : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x := by
    intro x hx
    rw [WritesWithin.createProgramAddress _ _ _ _ (by omega) _ _ _ hc x (by unfold inSpan; omega)]
    refine hframe.1 x fun h => ?_
    rcases h with h | h
    · omega
    · have P : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 88 → ¬ SymExec.WSpan (buf + o) n x := fun o n le h => by
        have bo := b0 o (by omega)
        unfold SymExec.WSpan at h
        have := x.toNat_lt
        omega
      rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> exact P _ _ (by decide) h
  have shape := create_sp hc
  have hsp : u.stackSp = buf := by rw [shape, hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]; rfl
  have whole : u = { s with mem := u.mem, stackSp := u.stackSp } := by
    rw [hsp]; refine shape.trans ?_
    rw [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]; rfl
  clear hframe
  svm_symexec h
  subst hpost
  have same {q : Ptr} (lo : ACC_MEM_LO.toNat ≤ q.toNat) (hi : q.toNat + 32 < 2 ^ 64) : readPubkey t q = readPubkey s q :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx => by unfold inSpan at hx; exact keep x (by omega)
  have mid {q : Ptr} (lo : ACC_MEM_LO.toNat ≤ q.toNat) (hi : q.toNat + 32 < 2 ^ 64) : readPubkey s₁ q = readPubkey s q := by
    rw [hs₁]; rfl
  refine ⟨?_, whole, keep, by rw [hsp]; omega⟩
  have D := derives (by omega) (by omega) k₁ k₂ p₁ p₂ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hc hreq
  rw [mid k₁ k₂, mid p₁ p₂] at D
  rw [D, ← hreq_1, same v₁ v₂]
end Lock15
