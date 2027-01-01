/- Instruction 5, the graduation, from the bytes of the transaction to the accounts on the chain. -/
import Graduate.Whole.Start
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Graduate.Whole
open Graduate.Program Graduate.Rules
set_option maxHeartbeats 2000000

/-- The program's check, in whole numbers, is the one of the rules. -/
theorem moment {vSol vTok : UInt64} (high : vTok.toNat ≤ T0) :
    vSol ≥ (vTok * 3 + 7299) / 7300 ↔ V0 * vTok.toNat ≤ GAP * vSol.toNat := by
  have hT : T0 = 1073000000000000 := rfl
  have hV : V0 = 30000000000 := rfl
  have hG : GAP = 73000000000000 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have a : (vTok * 3).toNat = vTok.toNat * 3 := by rw [UInt64.toNat_mul, e3, Nat.mod_eq_of_lt (by omega)]
  have b : (vTok * 3 + 7299).toNat = vTok.toNat * 3 + 7299 := by
    have e : (7299 : UInt64).toNat = 7299 := rfl
    rw [u64_add_toNat_noWrap (by omega), a, e]
  have d : ((vTok * 3 + 7299) / 7300).toNat = (vTok.toNat * 3 + 7299) / 7300 := by rw [UInt64.toNat_div, b]; rfl
  show (vTok * 3 + 7299) / 7300 ≤ vSol ↔ _
  rw [UInt64.le_iff_toNat_le, d, hV, hG]
  omega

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
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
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
      graduate a0) hBranch
  unfold requireCurve graduate at hBranch
  svm_peel_prefix hBranch with b
  have h1 : 1 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch
  rw [show accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 from rfl] at *
  simp only [dataW] at hreq_4 hreq_5 hs₁ hs₂ hs₃
  have k0 := key_at (by omega) hk
  subst k0
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  rw [show b.acct ⟨0, by omega⟩ = A from acctOrEmpty_eq hA] at a0
  have lo := a0.lo; have hi := a0.hi; have dp := a0.dp
  have wd104 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + oVSol) = byteArrayReadU64 A.data 104 := a0.word (o := 104) (by omega)
  have wd112 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + oVTok) = byteArrayReadU64 A.data 112 := a0.word (o := 112) (by omega)
  have wdS : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 0) + oStage) = stageByte s.pool :=
    (a0.bytes 2 (by omega)).trans (sh.stage _ hA)
  rw [wdS] at hreq_4
  have curve : s.pool = false := by
    cases p : s.pool
    · rfl
    · rw [p] at hreq_4; exact absurd hreq_4 (by decide)
  rw [wd112] at hreq_5 hs₃
  rw [wd104] at hreq_5 hs₂
  have hT : T0 = 1073000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  have hV : V0 = 30000000000 := rfl
  have hG : GAP = 73000000000000 := rfl
  have high := g.vTokHigh
  rw [curve] at high; simp only [gapTok] at high
  have hP : STOP = 279000000000000 := rfl
  have some_ := g.vTokLow
  rw [curve] at some_; simp only [minTok] at some_
  have price : V0 * s.vTok ≤ GAP * s.vSol := by rw [← vT, ← vS]; exact (moment (by omega)).mp hreq_5
  have above : V0 < s.vSol := by rw [hV, hG] at price; omega
  obtain ⟨w2, w104, w112, mem⟩ := three_writes (P := AccountView.dataPtr (b.slotPtr 0)) (by omega) hs₁ hs₂ hs₃
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => mem x (by omega) (by omega), a0.lam]
  obtain ⟨A', hA', oA', zA', lA', bytes, words⟩ := slot_back bounds b nd (i := 0) (by omega) hA (a0.w.mp hreq) (post := post)
    (fun x _ _ => mem x (by omega) (by omega)) (fun x _ _ => mem x (by omega) (by omega)) (by rw [lam]; exact live _ (a0.w.mp hreq) _ hA)
  have other : ∀ k' a, k' ≠ (metas[0]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a := by
    intro k' a ne ha
    refine same_back bounds b nd ha live fun j hj hkj x x1 x2 => ?_
    have j0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact ne hkj.symm)
    have := slot_order bounds b nd j0 hj
    rw [show b.acct ⟨0, _⟩ = A from acctOrEmpty_eq hA] at this
    exact mem x (by omega) (by omega)
  have at_ : ∀ i, i < 136 → (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
    intro i hi
    have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), dp, this]
  have byte : ∀ i, i < 136 → i ≠ 2 → (i < 104 ∨ 120 ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i := by
    intro i hi i2 out_
    have := at_ i hi
    rw [← bytes i (by omega), ← a0.bytes i (by omega)]
    exact mem _ (by omega) (by omega)
  have vk : byteArrayReadPubkey A'.data 40 = byteArrayReadPubkey A.data 40 :=
    pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega)
  have vne : byteArrayReadPubkey A.data 40 ≠ (metas[0]'(by omega)).key := by
    intro h; rw [h, hA] at hv; cases hv; omega
  have hv' := other _ _ vne hv
  rw [← com] at hA' hv' other
  refine ⟨{ s with pool := true, vSol := s.vSol - V0, vTok := s.vTok - GAP },
    by unfold step; exact ite_eq_left (show Ready s from ⟨curve, price⟩), ⟨sh.rentPos, ?_, A', hA', oA'.trans oA, by omega, ?_, ?_, ?_, ?_, ?_, ?_, v,
    by rw [vk]; exact hv', zv, av⟩, ?_, other⟩
  · intro a ha
    rw [hA'] at ha; cases ha
    rw [← bytes 2 (by omega)]; exact w2
  · exact (byte 0 (by omega) (by omega) (by omega)).trans bA
  · rw [words 104 (by omega)]; refine (congrArg UInt64.toNat w104).trans ?_
    have e : v0.toNat = V0 := by decide
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), vS, e]
  · rw [words 112 (by omega)]; refine (congrArg UInt64.toNat w112).trans ?_
    have e : gapCoins.toNat = GAP := by decide
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), vT, e]
  · rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact cF
  · rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact pF
  · rw [lA', lam]; exact lA
  · rw [acctOrEmpty_eq hA', acctOrEmpty_eq hA, lA', lam]
/-- Instruction 5, whole. If the network accepts a graduation and something changed, then the right moment had come, the
coin was still on its curve, and the change is exactly the graduation of the rules. The account keeps its owner and every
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
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute
    (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup) exec changed).unpack
  exact graduate_of_run bounds nodup room opcode run live g hk sh com

end Graduate.Whole
