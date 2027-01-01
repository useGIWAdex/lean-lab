/- The call that a token transfer makes: the tables it writes on the stack, and that it writes nowhere else. Adapted from
lean-svm's `CallRecord.transferChecked_record`, which says it for the accounts only. -/
import Lock15.Env
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CallRecord LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTransferAuto WireAuto.CpiBufAuto
namespace Lock15
set_option maxHeartbeats 1000000

/-- `w` is `s` with other bytes on the stack, `x` has the tables of the call, and the call leads to `t`. -/
structure Sent (s t w x : SvmState) (call : CpiCallArgs) (slice : LeanSVM.ByteSlice) (data : List UInt8)
    (tokProg source mint dest authority : AccountView) : Prop where
  keep : ∀ a : UInt64, STACK_MEM_HI.toNat ≤ a.toNat → w.mem a = s.mem a
  high : w.stackSp.toNat ≤ STACK_MEM_HI.toNat
  wire : CpiInvokeSpec w x call tokProg slice [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)]
    [source, mint, dest, authority]
  step : CpiStep call 0 x t
  bytes : memReadBytes x.mem slice.ptr slice.len.toNat = data

theorem sent_body {tokProg source mint dest authority : AccountView} {accs signers : Ptr}
    {amount : UInt64} {decimals : UInt8} {s t : SvmState}
    (windows : ∀ a ∈ [tokProg, source, mint, dest, authority], AccWindow a)
    (low : 344 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h0 : s.readU64 accs = source) (h1 : s.readU64 (accs + 8) = mint) (h2 : s.readU64 (accs + 16) = dest)
    (h3 : s.readU64 (accs + 24) = authority)
    (run : mirrorExecTransferChecked tokProg accs amount decimals signers s = .ok () t) :
    ∃ w x call slice, Sent s t w x call slice (transferCheckedData amount decimals) tokProg source mint dest authority := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold mirrorExecTransferChecked at run
  obtain ⟨source', s1, l0, run⟩ := (bind_ok_iff ..).mp run
  cases l0
  obtain ⟨_, _, c0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked0, kept0⟩ := inputAddr_inv c0
  rw [checked0, kept0] at run
  obtain ⟨mint', s2, l1, run⟩ := (bind_ok_iff ..).mp run
  cases l1
  obtain ⟨_, _, c1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked1, kept1⟩ := inputAddr_inv c1
  rw [checked1, kept1] at run
  obtain ⟨dest', s3, l2, run⟩ := (bind_ok_iff ..).mp run
  cases l2
  obtain ⟨_, _, c2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked2, kept2⟩ := inputAddr_inv c2
  rw [checked2, kept2] at run
  obtain ⟨authority', s4, l3, run⟩ := (bind_ok_iff ..).mp run
  cases l3
  obtain ⟨_, _, c3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨checked3, kept3⟩ := inputAddr_inv c3
  rw [checked3, kept3] at run
  rw [show accs + 0 = accs from u64_add_0 _] at run
  rw [h0, h1, h2, h3] at run
  obtain ⟨buf, s5, alloc, run⟩ := (bind_ok_iff ..).mp run
  have h344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨atBuf, -, rfl⟩ := SplTokenSpecs.stackAlloc_ok (n := 344) (by decide) (by omega) alloc
  have bufNat : buf.toNat = s.stackSp.toNat - 344 := by
    rw [atBuf]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have off (k : UInt64) (small : k.toNat ≤ 344) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have o40 : (buf + 40).toNat = buf.toNat + 40 := off 40 (by decide)
  have o104 : (buf + 104).toNat = buf.toNat + 104 := off 104 (by decide)
  have o328 : (buf + 328).toNat = buf.toNat + 328 := off 328 (by decide)
  let data := IxBytes.u8 12 (IxBytes.u64 amount (IxBytes.u8 decimals IxBytes.nil))
  have len : data.byteLen = 10 := rfl
  let start : SvmState := { s with stackSp := buf }
  obtain ⟨u, same, bytes, kept, sp, handler, caller, trace, privileges, -, -, alloc', lens, -⟩ :=
    IxBytes.write_spec (buf + 328) 0 data (Pure.pure ()) start (by
      rw [u64_add_0, o328, len]
      omega) (by
      rw [len]
      decide)
  rw [u64_add_0, len] at bytes kept
  rw [o328] at kept
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 104,
    [(source, 1, 0), (mint, 0, 0), (dest, 1, 0), (authority, 0, 1)], [source, mint, dest, authority],
    signers, if signers == 0 then 0 else 1⟩
  have split : ∃ v, marshalLayout .metasFirst L tokProg ⟨buf + 328, 10⟩ u = .ok () v ∧
      CpiStep L.call 0 v t := by
    have eq : (marshalLayout .metasFirst L tokProg ⟨buf + 328, 10⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 104) 4 signers (if signers == 0 then 0 else 1) >>= fun rc =>
          SolanaM.require (rc == 0) rc) u = .ok () t := by
      have written : data.emit (buf + 328) 0 (Pure.pure ()) start = .ok () u := same
      cases written
      have a1 : buf + 40 + 16 = buf + 56 := by
        rw [u64_add_assoc]
        rfl
      have a2 : buf + 40 + 32 = buf + 72 := by
        rw [u64_add_assoc]
        rfl
      have a3 : buf + 40 + 48 = buf + 88 := by
        rw [u64_add_assoc]
        rfl
      have b1 : buf + 56 + 16 = buf + 72 := by
        rw [u64_add_assoc]
        rfl
      have b2 : buf + 72 + 16 = buf + 88 := by
        rw [u64_add_assoc]
        rfl
      have c1 : buf + 104 + 56 = buf + 160 := by
        rw [u64_add_assoc]
        rfl
      have c2 : buf + 104 + 112 = buf + 216 := by
        rw [u64_add_assoc]
        rfl
      have c3 : buf + 104 + 168 = buf + 272 := by
        rw [u64_add_assoc]
        rfl
      have d1 : buf + 160 + 56 = buf + 216 := by
        rw [u64_add_assoc]
        rfl
      have d2 : buf + 216 + 56 = buf + 272 := by
        rw [u64_add_assoc]
        rfl
      simp only [marshalLayout, writeMetasList, writeInfosList, L, a1, b1, b2, c1, d1, d2, bind_assoc, pure_bind]
      simp only [a1, a2, a3, c1, c2, c3] at run
      exact run
    obtain ⟨_, v, write, rest⟩ := (bind_ok_iff ..).mp eq
    exact ⟨v, write, cpi_require_rc0_elim (err := id) rest⟩
  obtain ⟨v, write, step⟩ := split
  have fit : L.Fits buf (buf + 328) := by
    have e1 : L.ixPtr = buf := rfl
    have e2 : L.metasPtr = buf + 40 := rfl
    have e3 : L.infosPtr = buf + 104 := rfl
    have n4 : L.entries.length = 4 := rfl
    have m4 : L.views.length = 4 := rfl
    constructor
    all_goals
      simp only [e1, e2, e3, n4, m4, o40, o104, o328]
      omega
  have uAbove (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s.mem x :=
    kept x (Or.inr (by omega))
  have scratch : CpiScratchFrame buf (buf + 328) { u with stackSp := buf + 328 } u :=
    ⟨sp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  have window (a : AccountView) (member : a ∈ [tokProg, source, mint, dest, authority]) := windows a member
  have live (a : AccountView) (member : a ∈ [tokProg, source, mint, dest, authority]) :
      (buf + 328).toNat ≤ a.toNat ∧ a.toNat + 40 ≤ 2 ^ 64 := by
    have := window a member
    omega
  have step' : CpiStep L.call 0 v t := step
  have sent : memReadBytes v.mem (buf + 328) 10 = data.toBytes := by
    have frame := (marshalLayout_spec fit scratch (Nat.le_refl _) (fun a member => window a
      (List.mem_cons_of_mem _ member)) write).2
    refine Eq.trans (memReadBytes_congr_ext (by omega) fun i hi => ?_) bytes
    have at_ : (buf + 328 + UInt64.ofNat i).toNat = (buf + 328).toNat + i := by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
    exact frame.outside _ (Or.inr (by
      change (buf + 328).toNat ≤ _
      omega))
  exact ⟨{ u with stackSp := buf + 328 }, v, L.call, ⟨buf + 328, 10⟩, fun a far => uAbove a far, by
      change (buf + 328).toNat ≤ _
      omega, (marshalLayout_spec fit scratch (Nat.le_refl _) (fun a member => window a
      (List.mem_cons_of_mem _ member)) write).1, step', sent⟩

private theorem alloc_store4_ptrs
    {n : UInt64} {v0 v1 v2 v3 : UInt64} {s0 t : SvmState} {k : Ptr → SolanaM Unit}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hn : 32 ≤ n.toNat)
    (hLo : n.toNat ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (stackAlloc n >>= fun a => storeU64 a 0 v0 >>= fun _ => storeU64 a 8 v1 >>= fun _ =>
      storeU64 a 16 v2 >>= fun _ => storeU64 a 24 v3 >>= fun _ => k a) s0 = .ok () t) :
    ∃ a sA0, a.toNat + n.toNat = s0.stackSp.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA0.cpiHandler = s0.cpiHandler ∧ sA0.callerProgramId = s0.callerProgramId ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA0.callerSlots = s0.callerSlots ∧ sA0.stackSp = a ∧
      (∀ x, ¬ inSpanNat a 32 x → sA0.mem x = s0.mem x) ∧
      sA0.readU64 a = v0 ∧ sA0.readU64 (a + 8) = v1 ∧
      sA0.readU64 (a + 16) = v2 ∧ sA0.readU64 (a + 24) = v3 ∧ k a sA0 = .ok () t := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  simp only [bind_ok_iff] at run
  obtain ⟨a, s1, hAlloc, _, s2, hW0, _, s3, hW1, _, s4, hW2, _, sA0, hW3, hK⟩ := run
  obtain ⟨_, hAHi, hs1⟩ := stackAlloc_ok (n := n) hAlign hLo hAlloc
  have hsA0 : sA0 = writePubkey s1 a ⟨v0, v1, v2, v3⟩ := by
    rw [storeU64_ok_elim hW3, storeU64_ok_elim hW2, storeU64_ok_elim hW1, storeU64_ok_elim hW0, u64_add_0]
    rfl
  subst hsA0
  have hS4 := store4_u64_spec (a := a) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (s := s1) (by omega)
  exact ⟨a, _, by omega, by omega, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl, hs1 ▸ rfl,
    fun x hx => hs1 ▸ hS4.2.2.2.2 x hx, hS4.1, hS4.2.1, hS4.2.2.1, hS4.2.2.2.1, hK⟩

private theorem pda3_stores_lens {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s sPost : SvmState} (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : (storeU32 sbuf 0 tagU32 >>= fun _ => storeU8 sbuf 4 bump >>= fun _ =>
      storeU64 (sbuf + 8) 0 sbuf >>= fun _ => storeU64 (sbuf + 8) 8 4 >>= fun _ =>
      storeU64 (sbuf + 8) 16 keySeedPtr >>= fun _ => storeU64 (sbuf + 8) 24 32 >>= fun _ =>
      storeU64 (sbuf + 8) 32 (sbuf + 4) >>= fun _ => storeU64 (sbuf + 8) 40 1 >>= fun _ =>
      storeU64 (sbuf + 56) 0 (sbuf + 8) >>= fun _ => storeU64 (sbuf + 56) 8 3 >>= fun _ => k) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.callerSlots = s.callerSlots ∧
      Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ k s' = .ok () sPost := by
  obtain ⟨s', hSp, hH, hC, -, -, ⟨hP, hSlots⟩, hBuf, hOut, hk⟩ := pda3_stores_bind_ok (k := pure ()) hNW rfl
  cases hk
  exact ⟨_, hSp, hH, hC, hP, hSlots, hBuf, hOut, hOk⟩

theorem sent {tokProg src mint dst auth : AccountView} {amount : UInt64} {dec : UInt8} {tg : UInt32} {k : Ptr}
    {bump : UInt8} {s t : SvmState} (windows : ∀ a ∈ [tokProg, src, mint, dst, auth], AccWindow a)
    (low : 449 ≤ s.stackSp.toNat) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned tokProg src mint dst auth amount dec tg k bump s = .ok () t) :
    ∃ w x call slice, Sent s t w x call slice (transferCheckedData amount dec) tokProg src mint dst auth := by
  have : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold CPI.tokenTransferCheckedSigned at run
  obtain ⟨a, sA0, hSpEq, hAHi, hH0, hC0, hP0, hL0, hSp0, hOut0, r0, r1, r2, r3, run⟩ :=
    alloc_store4_ptrs (n := 104) (by decide) (by decide) (by omega) high run
  have ha32 : (a + 32).toNat = a.toNat + 32 := SplTokenSpecs.ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (u64_add_assoc a 32 8).symm,
    show a + 88 = a + 32 + 56 from (u64_add_assoc a 32 56).symm] at run
  obtain ⟨sA, hASp, hAH, hAC, hAPriv, hALens, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_lens (by omega) run
  have hEq (off : UInt64) (ho : off.toNat ≤ 24) : sA.readU64 (a + off) = sA0.readU64 (a + off) :=
    have := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
    have : (8 : UInt64).toNat = 8 := rfl
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x fun hin => Nat.not_lt_of_le (ha32 ▸ hin.1) (Nat.lt_of_lt_of_le hx.2 (by omega))
  have above : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sA.mem x = s.mem x := fun x hx =>
    (hPdaOut x fun hin => by have := hin.2; omega).trans (hOut0 x fun hin => by have := hin.2; omega)
  have spA : sA.stackSp = a := hASp.trans hSp0
  obtain ⟨w, x, call, slice, S⟩ := sent_body windows (by rw [spA]; omega) (by rw [spA]; exact hAHi)
    ((u64_add_0 a ▸ hEq 0 (by decide)).trans r0) ((hEq 8 (by decide)).trans r1)
    ((hEq 16 (by decide)).trans r2) ((hEq 24 (by decide)).trans r3) hExec
  exact ⟨w, x, call, slice, fun y hy => (S.keep y hy).trans (above y hy), S.high, S.wire, S.step, S.bytes⟩
end Lock15
