/- What another program is shown in a call: nothing but the accounts, the instruction and the seeds. The part that is
the same for every program of the lab. `lean-svm certify --kernel-proof` asks it of a program that calls others. -/
import LeanSVM.Verify.CpiSafeTactic
import LeanSVM.Verify.CpiSafeSpl
import LeanSVM.Verify.CpiSafeCalm
import LeanSVM.Verify.CpiSafeDispatch
import LeanSVM.Verify.CpiSafeCreate
set_option autoImplicit false
namespace Seen
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.RuntimeCpiPrivacy
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiSafeRaw LeanSVM.Verify.CpiSafeFrame LeanSVM.Verify.CpiSafeEntry
open LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeSeeds LeanSVM.Verify.CpiSafeCalm LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.VerifiedCpiHandler

/-- A theorem that its module keeps to itself. -/
elab "of% " m:ident n:ident : term => do
  let name := Lean.mkPrivateNameCore m.getId n.getId
  Lean.Meta.mkConstWithFreshMVarLevels name

/-- A step that only reads: it doesn't look at the handler of calls and leaves the state. -/
structure Reads {α : Type} (act : SolanaM α) : Prop where
  blind : Blind act
  same : ∀ s a t, act s = .ok a t → t = s

theorem Reads.pure {α : Type} (a : α) : Reads (Pure.pure a : SolanaM α) := ⟨fun _ _ => rfl, fun _ _ _ h => by cases h; rfl⟩
theorem Reads.fail {α : Type} (e : UInt64) : Reads (SolanaM.fail e : SolanaM α) := ⟨fun _ _ => rfl, fun _ _ _ h => by cases h⟩
theorem Reads.bind {α β : Type} {a : SolanaM α} {f : α → SolanaM β} (x : Reads a) (y : ∀ v, Reads (f v)) : Reads (a >>= f) :=
  ⟨x.blind.bind fun v => (y v).blind, fun s b t run => by
    obtain ⟨v, u, one, two⟩ := (bind_ok_iff ..).mp run
    exact ((y v).same _ _ _ two).trans (x.same _ _ _ one)⟩
theorem Reads.ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} (x : Reads a) (y : Reads b) : Reads (if c then a else b) := by
  split <;> assumption
theorem Reads.load8 (p : UInt64) : Reads (rawLoadU8 p) := ⟨fun _ _ => rfl, fun _ _ _ h => by cases h; rfl⟩
theorem Reads.load32 (p : UInt64) : Reads (rawLoadU32 p) := ⟨fun _ _ => rfl, fun _ _ _ h => by cases h; rfl⟩
theorem Reads.load64 (p : UInt64) : Reads (rawLoadU64 p) := ⟨fun _ _ => rfl, fun _ _ _ h => by cases h; rfl⟩
theorem Reads.at8 (p o : UInt64) : Reads (loadU8 p o) := Reads.load8 _
theorem Reads.at32 (p o : UInt64) : Reads (loadU32 p o) := Reads.load32 _
theorem Reads.at64 (p o : UInt64) : Reads (loadU64 p o) := Reads.load64 _
theorem Reads.require (b : Bool) (e : UInt64) : Reads (SolanaM.require b e) := by
  cases b
  · exact Reads.fail e
  · exact Reads.pure ()

theorem Reads.flag (a : AccountView) : Reads (AccountView.isSigner a) ∧ Reads (AccountView.isWritable a) ∧
    Reads (AccountView.dataLen a) ∧ (∀ o, Reads (AccountView.readDataU8 a o)) ∧ (∀ o, Reads (AccountView.readDataU64 a o)) :=
  ⟨(Reads.load8 _).bind fun _ => .pure _, (Reads.load8 _).bind fun _ => .pure _, Reads.load64 _, fun _ => Reads.load8 _,
    fun _ => Reads.load64 _⟩

theorem Reads.keys (a b : Ptr) : Reads (pubkeyEq a b) := by
  unfold pubkeyEq
  repeat first
    | exact .pure _ | exact .load64 _ | apply Reads.ite | refine Reads.bind ?_ fun _ => ?_

theorem Reads.tokenProg (a : AccountView) : Reads (CPI.checkTokenProg a) := by
  unfold CPI.checkTokenProg loadU64
  repeat first
    | exact .require _ _ | exact .load64 _ | refine Reads.bind ?_ fun _ => ?_

/-- The sums of the library only look at their numbers. -/
theorem Reads.math : (∀ a b, Reads (checkedAdd64 a b)) ∧ (∀ a b e, Reads (checkedSub64 a b e)) :=
  ⟨fun a b => ⟨by calm, PureM.checkedAdd64 a b⟩, fun a b e => ⟨by calm, PureM.checkedSub64 a b e⟩⟩

theorem Reads.mul (a b c : UInt64) : Reads (Math.mulDiv64 a b c) :=
  ⟨by calm, fun _ _ _ h => ((Math.mulDiv64_ok_iff ..).mp h).2.2⟩

theorem Reads.systemProg (a : AccountView) : Reads (CPI.checkSystemProg a) := by
  unfold CPI.checkSystemProg loadU64
  repeat first
    | exact .require _ _ | exact .load64 _ | refine Reads.bind ?_ fun _ => ?_

variable [GuardCode] {C : Clear}

/-! ## One step at a time -/

theorem read_step {α β : Type} {a : SolanaM α} {k : α → SolanaM β} {s : SvmState} (r : Reads a)
    (rest : ∀ v, Same C (k v) s) : Same C (a >>= k) s :=
  blind_step r.blind s fun v t run => by rw [r.same _ _ _ run]; exact rest v

theorem require_step {β : Type} {b : Bool} {e : UInt64} {k : Unit → SolanaM β} {s : SvmState}
    (rest : b = true → Same C (k ()) s) : Same C (SolanaM.require b e >>= k) s := by
  cases b
  · rfl
  · exact rest rfl

theorem assoc_step {α β γ : Type} {a : SolanaM α} {f : α → SolanaM β} {k : β → SolanaM γ} {s : SvmState}
    (rest : Same C (a >>= fun v => f v >>= k) s) : Same C ((a >>= f) >>= k) s := by
  rw [bind_assoc]; exact rest

theorem pure_step {α β : Type} {v : α} {k : α → SolanaM β} {s : SvmState} (rest : Same C (k v) s) :
    Same C ((Pure.pure v : SolanaM α) >>= k) s := rest

/-- The input is still laid out as at the start, and `room` bytes of the frame are free. -/
structure At (specs : List SerializedAccSpec) (ixLen : UInt64) (room : Nat) (s : SvmState) : Prop where
  valid : ValidSerializedInput s ACC_MEM_LO specs ixLen
  slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs
  each : ∀ cs ∈ s.callerSlots, LeanSVM.Compiler.CpiContract.Slot cs
  low : AllocBound.frameTop callDepthCpi + room ≤ s.stackSp.toNat
  high : s.stackSp.toNat ≤ stackCell.toNat

theorem next_step {β : Type} {specs : List SerializedAccSpec} {ixLen : UInt64} {room : Nat} {s : SvmState}
    (at_ : At specs ixLen room s) {i : Nat} (h : i < specs.length) {k : AccountView → SolanaM β}
    (rest : Same C (k (accPtr ACC_MEM_LO specs (i + 1))) s) :
    Same C (AccountView.nextCursor (accPtr ACC_MEM_LO specs i) >>= k) s :=
  blind_step (nextCursor_blind _) s fun v t run => by
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj ((at_.valid.nextCursor_at h).symm.trans run)
    exact rest

theorem nonDup_step {β : Type} {specs : List SerializedAccSpec} {ixLen : UInt64} {room : Nat} {s : SvmState}
    (at_ : At specs ixLen room s) {i : Nat} (h : i < specs.length) {e : UInt64} {k : Unit → SolanaM β}
    (rest : dupAt specs i = false → Same C (k ()) s) :
    Same C (AccountView.requireNonDup (accPtr ACC_MEM_LO specs i) e >>= k) s :=
  blind_step (requireNonDup_blind _ _) s fun v t run => by
    have read := (of% LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeParse.dup_read) at_.valid h e
    rw [read] at run
    cases dup : dupAt specs i with
    | true => rw [dup] at run; cases run
    | false => rw [dup] at run; cases run; exact rest dup

omit [GuardCode] in
/-- The accounts that were checked to be no duplicates, as a call needs them. -/
theorem At.holds {specs : List SerializedAccSpec} {ixLen : UInt64} {room : Nat} {s : SvmState}
    (at_ : At specs ixLen room s) (ks : List Nat) (each : ∀ i ∈ ks, i < specs.length ∧ dupAt specs i = false) :
    Holds (ks.map (accPtr ACC_MEM_LO specs)) s := by
  refine ⟨⟨at_.each, fun a h => ?_, fun a ha b hb => ?_⟩, at_.high⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact (parsed_account at_.valid (each i hi).1 (each i hi).2 at_.slots).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact (of% LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.CpiSafeEntry.parsed_apart) at_.valid (each i hi).1 (each j hj).1
      (each i hi).2 (each j hj).2 at_.slots

/-- A step that only writes in the free part of the stack. -/
theorem scratch_step {α β : Type} {specs : List SerializedAccSpec} {ixLen : UInt64} {room : Nat} {s : SvmState}
    (at_ : At specs ixLen room s) {a : SolanaM α} (quiet : CpiSafeBound.Quiet a) (scratch : Scratch a) {k : α → SolanaM β}
    (rest : ∀ v t, t.stackSp = s.stackSp → At specs ixLen room t → Same C (k v) t) : Same C (a >>= k) s :=
  quiet_bind quiet fun v t run slots => by
    have st := scratch _ _ _ run
    exact rest v t st.stack ⟨valid_above st.input at_.valid, slots.trans at_.slots, fun cs h => at_.each cs (slots ▸ h),
      by rw [st.stack]; exact at_.low, by rw [st.stack]; exact at_.high⟩

/-- Some bytes of stack. -/
theorem alloc_step {β : Type} {specs : List SerializedAccSpec} {ixLen : UInt64} {room : Nat} {s : SvmState} {n : UInt64}
    (at_ : At specs ixLen (room + n.toNat) s) (aligned : ((n + 7) &&& 0xfffffffffffffff8) = n) {k : Ptr → SolanaM β}
    (rest : ∀ buf t, buf.toNat + n.toNat = s.stackSp.toNat → t.stackSp = buf → At specs ixLen room t → Same C (k buf) t) :
    Same C (stackAlloc n >>= k) s :=
  quiet_bind (stackAlloc_quiet n) fun buf t run slots => by
    obtain ⟨e, rfl⟩ := (stackAlloc_ok_iff ..).mp run
    have low := at_.low
    have high := at_.high
    rw [aligned] at e
    have eq : buf.toNat + n.toNat = s.stackSp.toNat := by
      rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
      omega
    refine rest buf _ eq rfl ⟨ValidSerializedInput.of_mem_eq (s1 := s) rfl at_.valid, at_.slots, at_.each, ?_, ?_⟩
    · change _ ≤ buf.toNat; omega
    · change buf.toNat ≤ _; omega

omit [GuardCode] in
theorem clock_quiet' (buf : Ptr) : CpiSafeBound.Quiet (fun s => sysGetClock buf s) := by
  intro g c s
  have w : ∀ (s : SvmState) (p v : UInt64), ({ s with cpiHandler := g, callerSlots := c } : SvmState).writeU64 p v =
      { s.writeU64 p v with cpiHandler := g, callerSlots := c } :=
    fun s p v => (of% LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.CpiSafeEntry.writeU64_patch) s g c p v
  change sysGetClock buf _ = CpiSafeBound.patch g c (sysGetClock buf s)
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [w]
      rfl

theorem clock_scratch {buf : Ptr} (top : buf.toNat + 40 ≤ ACC_MEM_LO.toNat) : Scratch (fun s => sysGetClock buf s) := by
  intro s v t run
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  change sysGetClock buf s = _ at run
  unfold sysGetClock at run
  split at run
  · cases run; exact .refl _
  split at run
  · cases run
  · cases run
    have field : ∀ k : UInt64, k.toNat ≤ 32 → (buf + k).toNat = buf.toNat + k.toNat := fun k h => add_toNat (by omega)
    have at8 := field 8 (by decide)
    have at16 := field 16 (by decide)
    have at24 := field 24 (by decide)
    have at32 := field 32 (by decide)
    have n8 : (8 : UInt64).toNat = 8 := rfl
    have n16 : (16 : UInt64).toNat = 16 := rfl
    have n24 : (24 : UInt64).toNat = 24 := rfl
    have n32 : (32 : UInt64).toNat = 32 := rfl
    refine ⟨rfl, rfl, fun a high => ?_⟩
    have past : ∀ (t : SvmState) (p v : UInt64), p.toNat + 8 ≤ ACC_MEM_LO.toNat → (t.writeU64 p v).mem a = t.mem a :=
      fun t p v h => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega) (Or.inr (by omega))
    rw [past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega), past _ _ _ (by omega)]

/-- The clock is read into 40 bytes of stack that the program took. -/
theorem clock_step {β : Type} {specs : List SerializedAccSpec} {ixLen : UInt64} {room : Nat} {s : SvmState} {buf : Ptr}
    (at_ : At specs ixLen room s) (top : buf.toNat + 40 ≤ stackCell.toNat) {k : UInt64 → SolanaM β}
    (rest : ∀ v t, At specs ixLen room t → Same C (k v) t) :
    Same C ((sysGetClock buf : SolanaM UInt64) >>= k) s := by
  have cell : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  exact scratch_step at_ (clock_quiet' buf) (clock_scratch (by omega)) fun v t _ b => rest v t b

/-! ## Calls -/

/-- A call in the middle: what follows doesn't look at the handler. -/
theorem then_blind {β : Type} {a : SolanaM Unit} {k : Unit → SolanaM β} {s : SvmState} (first : Same C a s)
    (blind : ∀ v, Blind (k v)) : Same C (a >>= k) s := by
  change SolanaM.bind a k _ = setHandler _ (SolanaM.bind a k s)
  unfold SolanaM.bind
  rw [first]
  cases a s with
  | ok v t => exact blind v _ t
  | err c t => rfl

theorem system_step (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView} {s : SvmState}
    (holds : Holds accs s) {system from_ to_ : AccountView} {amount : UInt64} {k : Unit → SolanaM Unit}
    (systemIn : system ∈ accs) (fromIn : from_ ∈ accs) (toIn : to_ ∈ accs)
    (room : AllocBound.frameTop callDepthCpi + 200 ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → s.stackSp.toNat ≤ w.stackSp.toNat + 200 → Same C (k ()) w) :
    Same C (CPI.systemTransfer system from_ to_ amount >>= k) s :=
  (of% LeanSVM.Verify.CpiSafeCreate LeanSVM.Verify.CpiSafeCreate.transfer_same) covers holds systemIn fromIn toIn room
    fun w h low => rest w h low.1

/-- A token transfer that an account signs for. -/
theorem token_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView} {s : SvmState}
    (holds : Holds accs s) {tok source mint dest auth : AccountView} {amount : UInt64} {decimals : UInt8}
    (tokIn : tok ∈ accs) (sourceIn : source ∈ accs) (mintIn : mint ∈ accs) (destIn : dest ∈ accs) (authIn : auth ∈ accs)
    (room : AllocBound.frameTop callDepthCpi + 448 ≤ s.stackSp.toNat) :
    Same C (CPI.tokenTransferChecked tok source mint dest auth amount decimals) s := by
  have topCell := holds.stack
  have cellTop : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨F, hF⟩ : ∃ F, F = AllocBound.frameTop callDepthCpi := ⟨_, rfl⟩
  rw [← hF] at room
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [(of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.transfer_eq)]
  refine quiet_bind (stackAlloc_quiet _) fun a4 u alloc _ => ?_
  obtain ⟨e, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show ((32 + 7 : UInt64) &&& 0xfffffffffffffff8) = 32 by decide] at e
  have at_ : a4.toNat + 32 = s.stackSp.toNat := by
    rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
    omega
  refine quiet_bind ((storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
    (storeU64_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _) fun _ v stored _ => ?_
  obtain ⟨stays, r0, r8, r16, r24⟩ := (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.pointers) (by omega) stored
  have held : Holds accs v := holds.of_same stays.input stays.slots (by
    rw [stays.stack]
    change a4.toNat ≤ _
    omega)
  have vSp : v.stackSp = a4 := stays.stack
  exact (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.exec_same) covers held tokIn sourceIn mintIn destIn authIn
    r0 r8 r16 r24 (by rw [vSp, ← hF]; omega) (by simpa using SeedsKept.none v.stackSp v.mem 0)

/-- A token transfer that the program signs for, with the tag, the address of an account and the bump. -/
theorem signed_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView} {s : SvmState}
    (holds : Holds accs s) {tok source mint dest auth seed : AccountView} {amount : UInt64} {decimals bump : UInt8}
    {tag : UInt32} (tokIn : tok ∈ accs) (sourceIn : source ∈ accs) (mintIn : mint ∈ accs) (destIn : dest ∈ accs)
    (authIn : auth ∈ accs) (seedIn : seed ∈ accs) (room : AllocBound.frameTop callDepthCpi + 448 ≤ s.stackSp.toNat) :
    Same C (CPI.tokenTransferCheckedSigned tok source mint dest auth amount decimals tag (AccountView.keyPtr seed) bump) s := by
  have topCell := holds.stack
  have cellTop : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨F, hF⟩ : ∃ F, F = AllocBound.frameTop callDepthCpi := ⟨_, rfl⟩
  rw [← hF] at room
  have h104 : (104 : UInt64).toNat = 104 := rfl
  rw [(of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.signed_eq)]
  refine quiet_bind (stackAlloc_quiet _) fun a4 u alloc _ => ?_
  obtain ⟨e, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show ((104 + 7 : UInt64) &&& 0xfffffffffffffff8) = 104 by decide] at e
  have at_ : a4.toNat + 104 = s.stackSp.toNat := by
    rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
    omega
  refine quiet_bind ((storeU64_quiet _ _ _).bind fun _ => (storeU64_quiet _ _ _).bind fun _ =>
    (storeU64_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _) fun _ v stored _ => ?_
  obtain ⟨stays, r0, r8, r16, r24⟩ := (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.pointers) (by omega) stored
  refine quiet_bind ((of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.seeds_quiet) _ _ _ _) fun _ w seeded _ => ?_
  have both := (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.seeds_scratch) (a4 := a4) (by omega) tag (AccountView.keyPtr seed) bump
  have low : Stays v w := both.1 _ _ _ seeded
  have spare : ∀ x : Ptr, x.toNat < a4.toNat + 32 → w.mem x = v.mem x := both.2 _ _ _ seeded
  have kept : ∀ off : UInt64, off.toNat ≤ 24 → w.readU64 (a4 + off) = v.readU64 (a4 + off) := fun off le => by
    have here : (a4 + off).toNat = a4.toNat + off.toNat := (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.field) (by omega)
    refine LeanSVM.Verify.MemBytes.readU64_congr fun k small => spare _ ?_
    have : (a4 + off + UInt64.ofNat k).toNat = a4.toNat + off.toNat + k := by
      rw [u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega), here]
    omega
  have held : Holds accs w :=
    holds.of_same (fun x h => (low.input x h).trans (stays.input x h)) (low.slots.trans stays.slots) (by
      rw [low.stack, stays.stack]
      change a4.toNat ≤ _
      omega)
  have wSp : w.stackSp = a4 := low.stack.trans stays.stack
  have keyAt := holds.input seed seedIn
  have keyNat : (AccountView.keyPtr seed).toNat = seed.toNat + 8 := by
    obtain ⟨_, _, high, _⟩ := keyAt.recorded
    exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have group : SeedsKept w.stackSp w.mem (a4 + 88) (if a4 + 88 == 0 then 0 else 1) := by
    have at88 : (a4 + 88).toNat = a4.toNat + 88 := (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.field) (by change a4.toNat + 88 ≤ _; omega)
    have nonzero : (a4 + 88 == 0) = false := beq_false_of_ne fun h => by
      rw [h] at at88
      change 0 = _ at at88
      omega
    rw [nonzero, wSp]
    obtain ⟨_, _, high, _⟩ := keyAt.recorded
    have := keyAt.low
    exact (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.seeds_kept) (by omega) (by omega) (by omega) (by omega) seeded
  exact (of% LeanSVM.Verify.CpiSafeSpl LeanSVM.Verify.CpiSafeSpl.exec_same) covers held tokIn sourceIn mintIn destIn authIn
    ((kept 0 (by decide)).trans r0) ((kept 8 (by decide)).trans r8) ((kept 16 (by decide)).trans r16)
    ((kept 24 (by decide)).trans r24) (by rw [wSp, ← hF]; omega) group

/-! ## The start of a program -/

omit [GuardCode] in
/-- A program that parses with `parseIxOnly`: it is enough to look at what it does with the parts. -/
theorem start {body : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM Unit}
    (same : ∀ [GuardCode] (specs : List SerializedAccSpec) (ixLen : UInt64) (ix : Ptr) (pid : Ptr) (s : SvmState),
      At specs ixLen 1000 s → specs.length < 2 ^ 64 →
      Same (Seen cpiPriv) (body (UInt64.ofNat specs.length, accPtr ACC_MEM_LO specs 0, ⟨ix, ixLen⟩, pid)) s) :
    RunsSameGuarded (fun _ => Seen cpiPriv) (fun input => Input.parseIxOnly input >>= body) := by
  intro x s contract _ _
  obtain ⟨specs, ixLen, valid, records⟩ := contract.callerSlotsValid
  rw [contract.ptrEq] at valid records
  have slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO specs :=
    (congrArg LeanSVM.Compiler.CompileProofs.SvmMeta.callerSlots contract.inputRep.2.symm).trans records
  have first : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
    have : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
    unfold accPtr Input.firstAccount
    rw [this]
    rfl
  have read {t : SvmState} (v : ValidSerializedInput t ACC_MEM_LO specs ixLen) :=
    (of% LeanSVM.Verify.CpiSafeDispatch LeanSVM.Verify.CpiSafeDispatch.ix_read) v
  rw [first] at read
  have at_ : At specs ixLen 1000 s := ⟨valid, slots, fun cs h => LeanSVM.Compiler.CpiContract.slot_of_valid valid cs (slots ▸ h),
    by rw [contract.modelStackStart]; decide, by rw [contract.modelStackStart]; decide⟩
  dsimp only
  rw [CheckedDispatch.bind_ok (read (ValidSerializedInput.of_mem_eq (s1 := s)
    (s2 := { s with cpiHandler := guardHandler (Seen cpiPriv) s.cpiHandler }) rfl valid)), CheckedDispatch.bind_ok (read valid)]
  exact same specs ixLen _ _ s at_ valid.lenLt64

omit [GuardCode] in
/-- The program checked that there are enough accounts. -/
theorem enough {specs : List SerializedAccSpec} (small : specs.length < 2 ^ 64) {k : UInt64}
    (h : decide (UInt64.ofNat specs.length ≥ k) = true) : k.toNat ≤ specs.length := by
  have := UInt64.le_iff_toNat_le.1 (of_decide_eq_true h)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this

/-! ## The walk over a program -/

macro "reads" : tactic => `(tactic| with_reducible repeat first
  | exact Reads.pure _ | exact Reads.fail _ | exact Reads.load8 _ | exact Reads.load32 _ | exact Reads.load64 _
  | exact Reads.at8 _ _ | exact Reads.at32 _ _ | exact Reads.at64 _ _
  | exact Reads.require _ _ | exact Reads.keys _ _ | exact Reads.tokenProg _
  | exact Reads.systemProg _ | exact Reads.mul _ _ _ | exact Reads.math.1 _ _ | exact Reads.math.2 _ _ _
  | exact (Reads.flag _).1 | exact (Reads.flag _).2.1 | exact (Reads.flag _).2.2.1
  | exact (Reads.flag _).2.2.2.1 _ | exact (Reads.flag _).2.2.2.2 _ | refine Reads.bind ?_ fun _ => ?_)

/-- One step before the first call: `a` is the fact `At`. -/
macro "step " a:ident : tactic => `(tactic| first
  | with_reducible refine require_step fun _ => ?_
  | with_reducible refine assoc_step ?_
  | (with_reducible refine nonDup_step $a ?_ fun fresh => ?_; · omega
     try simp only [Nat.zero_add, Nat.reduceAdd] at fresh)
  | (with_reducible refine next_step $a ?_ ?_; · omega
     try simp only [Nat.zero_add, Nat.reduceAdd])
  | with_reducible refine pure_step ?_
  | (with_reducible refine read_step ?_ fun _ => ?_; · solve | reads))

/-- The accounts with these numbers were checked. -/
macro "checked" : tactic => `(tactic| with_reducible (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first | omega | assumption))

/-- One of the accounts of the call. -/
macro "member" : tactic => `(tactic| simp only [List.map_cons, List.mem_cons, true_or, or_true])

/-- Deriving an address doesn't look at the handler of calls. -/
theorem derive_blind (a b c d : UInt64) : LeanSVM.Verify.CpiInvokeClear.Blind (createProgramAddress a b c d) := quiet_blind fun g slots s => by
  have rd : ∀ (p : UInt64) (n : Nat), ({ s with cpiHandler := g, callerSlots := slots } : SvmState).readBytes p n = s.readBytes p n :=
    fun p n => (of% LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafePda.readBytes_patch) g slots s p n
  change sysCreateProgramAddress a b c d { s with cpiHandler := g, callerSlots := slots } =
    CpiSafeBound.patch g slots (sysCreateProgramAddress a b c d s)
  unfold sysCreateProgramAddress
  rw [show ({ s with cpiHandler := g, callerSlots := slots } : SvmState).mem = s.mem from rfl]
  split
  · rfl
  split
  · rfl
  cases decodeSignerSeedGroup s.mem a b.toNat with
  | none => rfl
  | some bytes_ =>
    dsimp only
    rw [rd]
    split
    · split
      · rfl
      · rw [writeBytes_patch]; rfl
    · rfl

end Seen
