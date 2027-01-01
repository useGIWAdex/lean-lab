/- Instruction 5, the graduation, from the bytes of the transaction to the accounts on the chain. -/
import Promises.Whole.Start
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

/-- What the program writes: one byte and two words. -/
theorem three_writes {s s₁ s₂ t : SvmState} {P a b : UInt64} (fit : P.toNat + 136 < 2 ^ 64)
    (h₁ : s₁ = s.writeU8 (P + oStage) 0) (h₂ : s₂ = s₁.writeU64 (P + oVSol) a) (h₃ : t = s₂.writeU64 (P + oVTok) b) :
    t.mem (P + oStage) = 0 ∧ t.readU64 (P + 104) = a ∧ t.readU64 (P + 112) = b ∧
    ∀ x : UInt64, x.toNat ≠ P.toNat + 2 → (x.toNat < P.toNat + 104 ∨ P.toNat + 120 ≤ x.toNat) → t.mem x = s.mem x := by
  have a2 : (P + oStage).toNat = P.toNat + 2 := SplTokenSpecs.ptr_add 2 2 (by omega)
  have a104 : (P + oVSol).toNat = P.toNat + 104 := SplTokenSpecs.ptr_add 104 104 (by omega)
  have a112 : (P + oVTok).toNat = P.toNat + 112 := SplTokenSpecs.ptr_add 112 112 (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have a104' : (P + 104).toNat = P.toNat + 104 := a104
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₃, out _ _ _ _ (by omega) (by omega), h₂, out _ _ _ _ (by omega) (by omega), h₁]
    unfold SvmState.writeU8; simp
  · rw [h₃, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), h₂]
    exact readU64_writeU64_same' ..
  · rw [h₃]; exact readU64_writeU64_same' ..
  · intro x h h'
    rw [h₃, out _ _ _ _ (by omega) (by omega), h₂, out _ _ _ _ (by omega) (by omega), h₁,
      out8 _ _ _ _ fun e => h (by rw [e, a2])]

/-- What the graduation does to the account at `a`, for a coin with a curve and for a coin with a goal: the stage, and the
two numbers of the formula. Everything that it reads is in `hS … hT`. -/
theorem graduate_mem {s m : SvmState} {a : AccountView} {S : State} (g : Good S) (run : graduate a s = .ok () m) (fit : a.toNat + 304 < 2 ^ 64) (room : 8 ≤ s.stackSp.toNat)
    (hS : s.readU8 (AccountView.dataPtr a + oStage) = stageByte S.pool) (hG : s.readU8 (AccountView.dataPtr a + oGraduates) = gradByte S.cfg.graduates)
    (hv : (s.readU64 (AccountView.dataPtr a + oV0)).toNat = S.cfg.v0) (hs : (s.readU64 (AccountView.dataPtr a + oVSol)).toNat = S.vSol)
    (ht : (s.readU64 (AccountView.dataPtr a + oVTok)).toNat = S.vTok) :
    Ready S ∧ m.stackSp = s.stackSp ∧ m.unixTimestamp = s.unixTimestamp ∧ m.mem (AccountView.dataPtr a + oStage) = 0 ∧
    (m.readU64 (AccountView.dataPtr a + 104)).toNat = S.vSol - gapSol S.cfg false ∧
    (m.readU64 (AccountView.dataPtr a + 112)).toNat = S.vTok - gapTok S.cfg.graduates false ∧
    ∀ x : UInt64, x.toNat ≠ a.toNat + 90 → (x.toNat < a.toNat + 192 ∨ a.toNat + 208 ≤ x.toNat) → m.mem x = s.mem x := by
  have dp : (AccountView.dataPtr a).toNat = a.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hGap : GAP = 73000000000000 := rfl
  have hg : gapCoins.toNat = GAP := by decide
  unfold graduate at run
  svm_symexec run 3
  simp only [dataW] at run hreq
  rw [hS] at hreq
  have curve : S.pool = false := by
    cases p : S.pool
    · rfl
    · rw [p] at hreq; exact absurd hreq (by decide)
  rw [hG] at run
  cases way : S.cfg.graduates with
  | never =>
    rw [way] at run
    rw [ite_eq_right (by decide)] at run
    exact absurd (SymExec.step_require run).1 (by decide)
  | goal =>
    rw [way] at run
    rw [ite_eq_left (by decide)] at run
    svm_symexec run
    simp only [dataW] at *
    have half_ : S.vTok = HALF := by rw [← ht, hreq_1]; decide
    have a2 : (AccountView.dataPtr a + oStage).toNat = a.toNat + 90 := by
      have : oStage.toNat = 2 := rfl
      rw [u64_add_toNat_noWrap (by omega), dp]; omega
    have a104 : (AccountView.dataPtr a + oVSol).toNat = a.toNat + 192 := by
      have : oVSol.toNat = 104 := rfl
      rw [u64_add_toNat_noWrap (by omega), dp]; omega
    have a112 : (AccountView.dataPtr a + oVTok).toNat = a.toNat + 200 := by
      have : oVTok.toNat = 112 := rfl
      rw [u64_add_toNat_noWrap (by omega), dp]; omega
    have mem : ∀ x : UInt64, x.toNat ≠ a.toNat + 90 → m.mem x = s.mem x := fun x h => by
      rw [hs₁]; exact out8 _ _ _ _ fun e => h (by rw [e, a2])
    have e8 : (8 : UInt64).toNat = 8 := rfl
    refine ⟨⟨curve, .inr ⟨way, half_⟩⟩, by rw [hs₁]; rfl, by rw [hs₁]; rfl, by rw [hs₁]; unfold SvmState.writeU8; simp, ?_, ?_, fun x h _ => mem x h⟩
    · rw [show m.readU64 (AccountView.dataPtr a + 104) = s.readU64 (AccountView.dataPtr a + oVSol) from
        word_same (t := m) (p := AccountView.dataPtr a + oVSol) (by omega) fun x _ _ => mem x (by omega), hs, show gapSol S.cfg false = 0 from by unfold gapSol; rw [way]]; rfl
    · rw [show m.readU64 (AccountView.dataPtr a + 112) = s.readU64 (AccountView.dataPtr a + oVTok) from
        word_same (t := m) (p := AccountView.dataPtr a + oVTok) (by omega) fun x _ _ => mem x (by omega), ht]; rfl
  | curve =>
    rw [way] at run
    rw [ite_eq_right (by decide)] at run
    svm_symexec run
    obtain ⟨_, hq, same⟩ := (Math.mulDiv64_ok_iff ..).mp hmulDiv
    subst same
    simp only [dataW] at *
    have gs : gapSol S.cfg false = S.cfg.v0 := by unfold gapSol; rw [way]
    have price : S.cfg.v0 * S.vTok < GAP * S.vSol := by
      have lt := UInt64.lt_iff_toNat_lt.mp (by assumption : _ > moment)
      rw [hq, hg, hv, ht, hs] at lt
      rw [Nat.mul_comm GAP]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp lt
    have above := g.vSolLow
    rw [curve, gs] at above
    have some_ := g.vTokLow
    rw [curve, way] at some_
    have some_ : GAP ≤ S.vTok := Nat.le_trans (gap_le_min .curve false) some_
    obtain ⟨w2, w104, w112, mem⟩ := three_writes (P := AccountView.dataPtr a) (by omega) hs₂ hs₃ hs₄
    refine ⟨⟨curve, .inl ⟨way, price⟩⟩, by rw [hs₄, hs₃, hs₂]; rfl, by rw [hs₄, hs₃, hs₂]; rfl, w2, ?_, ?_, fun x h h' => mem x (by omega) (by omega)⟩
    · refine (congrArg UInt64.toNat w104).trans ?_
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hs, hv, gs]
    · refine (congrArg UInt64.toNat w112).trans ?_
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), ht, hg]; rfl

/-- `graduate_whole` below, said of a run of the program instead of a changed chain. -/
theorem graduate_of_run
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 5) {post : SvmState}
    (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    {c' : Chain} (com : c' = commitTx c metas signers post) :
    ∃ t, step s .graduate = some t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  revert run
  generalize hb : TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup = b
  intro run
  have nd : ∀ j, b.nonDup j = true := by subst hb; exact fun _ => rfl
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [show ((5 : UInt8) == 0) = false from rfl, show ((5 : UInt8) == 1) = false from rfl, show ((5 : UInt8) == 2) = false from rfl, show ((5 : UInt8) == 3) = false from rfl, show ((5 : UInt8) == 4) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 1) (body := fun a0 pid _ _ => do
      requireCurve a0 pid
      graduate a0
      watch a0 true) hBranch
  unfold requireCurve at hBranch
  svm_peel_prefix hBranch with b
  have h1 : 1 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 17
  rw [show accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 from rfl] at *
  obtain ⟨_, m, hg, last⟩ := (bind_ok_iff ..).mp hBranch
  have k0 := key_at (by omega) hk
  subst k0
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  rw [show b.acct ⟨0, by omega⟩ = A from acctOrEmpty_eq hA] at a0
  have lo := a0.lo; have hi := a0.hi; have dp := a0.dp
  have st0 : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 0) + oStage) = stageByte s.pool := (a0.bytes 2 (by omega)).trans (sh.more _ hA).stage
  obtain ⟨ready, sp, clock, w2, w104, w112, mem⟩ := graduate_mem g hg (by omega) (room0 b (n := 8) (by decide)).1 st0
    ((a0.bytes 3 (by omega)).trans (sh.more _ hA).graduates)
    ((congrArg UInt64.toNat (a0.word (o := 176) (by omega))).trans (sh.more _ hA).v0)
    ((congrArg UInt64.toNat (a0.word (o := 104) (by omega))).trans vS) ((congrArg UInt64.toNat (a0.word (o := 112) (by omega))).trans vT)
  have usp : 40 < m.stackSp.toNat ∧ m.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [sp, show b.sPre.stackSp = STACK_MEM_HI from rfl]; exact ⟨by decide, Nat.le_refl _⟩
  have away := (watch_ok last usp.1 usp.2 (by omega)).1
  have all : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat ≠ (b.slotPtr 0).toNat + 90 →
      (x.toNat < (b.slotPtr 0).toNat + 192 ∨ (b.slotPtr 0).toNat + 208 ≤ x.toNat) →
      (x.toNat < (b.slotPtr 0).toNat + 280 ∨ (b.slotPtr 0).toNat + 304 ≤ x.toNat) → post.mem x = b.sPre.mem x :=
    fun x h1 h2 h3 h4 => (away x h1 h4).trans (mem x h2 h3)
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => all x (by omega) (by omega) (by omega) (by omega), a0.lam]
  have wr : metaIsWritable metas (metas[0]'(by omega)).key = true := a0.w.mp (by assumption)
  obtain ⟨A', hA', oA', zA', lA', bytes, words⟩ := slot_back bounds b nd (i := 0) (by omega) hA wr (post := post)
    (fun x _ _ => all x (by omega) (by omega) (by omega) (by omega)) (fun x _ _ => all x (by omega) (by omega) (by omega) (by omega)) (by rw [lam]; exact live _ wr _ hA)
  have other : ∀ k' a, k' ≠ (metas[0]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a := by
    intro k' a ne ha
    refine same_back bounds b nd ha live fun j hj hkj x x1 x2 => ?_
    have j0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact ne hkj.symm)
    have := slot_order bounds b nd j0 hj
    rw [show b.acct ⟨0, _⟩ = A from acctOrEmpty_eq hA] at this
    exact all x (by omega) (by omega) (by omega) (by omega)
  have at_ : ∀ i, i < 216 → (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
    intro i hi
    have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), dp, this]
  have byte : ∀ i, i < 192 → i ≠ 2 → (i < 104 ∨ 120 ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i := by
    intro i hi i2 out_
    have := at_ i (by omega)
    rw [← bytes i (by omega), ← a0.bytes i (by omega)]
    exact all _ (by omega) (by omega) (by omega) (by omega)
  have from_ : ∀ i, i + 8 ≤ 192 → post.readU64 (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i) = m.readU64 (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i) := by
    intro i hi
    have := at_ i (by omega)
    exact word_same (by omega) fun x _ _ => away x (by omega) (by omega)
  have w2' : post.mem (AccountView.dataPtr (b.slotPtr 0) + oStage) = 0 := by
    have := at_ 2 (by omega)
    change (AccountView.dataPtr (b.slotPtr 0) + oStage).toNat = _ at this
    exact (away _ (by omega) (by omega)).trans w2
  have vk : byteArrayReadPubkey A'.data 40 = byteArrayReadPubkey A.data 40 :=
    pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega)
  have vne : byteArrayReadPubkey A.data 40 ≠ (metas[0]'(by omega)).key := by
    intro h; rw [h, hA] at hv; cases hv; omega
  have hv' := other _ _ vne hv
  rw [← com] at hA' hv' other
  have notes : ∀ μ, Notes c (metas[0]'(by omega)).key μ → Notes c' (metas[0]'(by omega)).key
      (μ.next (!s.pool) true (s.vSol - gapSol s.cfg false) (s.vTok - gapTok s.cfg.graduates false) (seen c.unixTimestamp)) := by
    intro μ n a ha
    rw [hA'] at ha; cases ha
    have := marks_next (pool := true) last usp.1 usp.2 (by omega) (d := A.data) (d' := A'.data) (fun i i1 i2 => by
        have q := at_ i (by omega)
        rw [← a0.word (by omega)]
        exact word_same (by omega) fun x _ _ => mem x (by omega) (by omega)) (fun i _ h => words i (by omega))
      (u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)) w2 w104 w112 (by rw [clock]) (n _ hA)
    rw [ready.1]
    exact this
  refine ⟨{ s with pool := true, vSol := s.vSol - gapSol s.cfg false, vTok := s.vTok - gapTok s.cfg.graduates false },
    by unfold step; exact ite_eq_left ready, ⟨sh.rentPos, ?_, A', hA', oA'.trans oA, by omega, ?_, ?_, ?_, ?_, ?_, ?_, v,
    by rw [vk]; exact hv', zv, av⟩, ?_, other, notes⟩
  · intro a ha
    rw [hA'] at ha; cases ha
    have m := sh.more _ hA
    exact ⟨by rw [← bytes 2 (by omega)]; exact w2', (byte 3 (by omega) (by omega) (by omega)).trans m.graduates,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.fee,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.cliff,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.stop,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.held,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.taken,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.v0,
      by rw [pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega), pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact m.apart⟩
  · exact (byte 0 (by omega) (by omega) (by omega)).trans bA
  · rw [words 104 (by omega), from_ 104 (by omega)]; exact w104
  · rw [words 112 (by omega), from_ 112 (by omega)]; exact w112
  · rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact cF
  · rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact pF
  · rw [lA', lam]; exact lA
  · rw [acctOrEmpty_eq hA', acctOrEmpty_eq hA, lA', lam]

/-- Instruction 5, whole. If the network accepts a graduation and something changed, then its creator had picked
a coin that grows, the right moment had come or the goal was reached, the coin had no pool yet, and the change is exactly the graduation of the rules. The account keeps its owner and every
lamport, and no other account on the chain is different: no SOL and no coin moved. Nobody has to sign.

Hypotheses: the transaction fits the network's limits (`bounds`) and lists each account once (`nodup`); its writable
accounts hold some lamports (`live`); and the account in place 0 shows a good state `s` (`hk`, `sh`, `g`). -/
theorem graduate_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 5)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t, step s .graduate = some t ∧ Shows c' progId k rent t ∧
      (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute
    (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup) exec changed).unpack
  exact graduate_of_run bounds nodup room opcode run live g hk sh com

end Promises.Whole
