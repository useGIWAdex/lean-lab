/- The two payout instructions, from the bytes of the transaction to the accounts on the chain. -/
import Promises.Matches
import Promises.Whole.Watch
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 1000000

/-- (from the compiler's own BondingCurve example) -/
theorem wrapPrefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n)
    {k : UInt64} {body : UInt64 → AccountView → Ptr → UInt64 → SolanaM Unit}
    (hRun : (SolanaM.require (UInt64.ofNat b.specs.length >= k) Err.notEnoughAccountKeys >>=
      fun _ => body (b.slotPtr 0) (b.ixSlice.ptr + b.ixSlice.len) b.ixSlice.ptr b.ixSlice.len)
      b.sPre = .ok () t) :
    (do
      let (cnt, a0, ixS, pid) ← Input.parseIxOnly ACC_MEM_LO
      SolanaM.require (cnt >= k) Err.notEnoughAccountKeys
      body a0 pid ixS.ptr ixS.len) b.sPre = .ok () t := by
  have hParse : Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat b.specs.length, b.slotPtr 0, b.ixSlice, b.ixSlice.ptr + b.ixSlice.len)
        b.sPre := by
    simpa only [TxSlotBundle.ixSlice, TxSlotBundle.slotPtr] using
      (DispatchAuto.AccountCursorChain.of_valid b.validInput).parse
  exact (bind_ok_iff ..).mpr ⟨_, _, hParse, hRun⟩

/-- What `claim` touches: two balances and one number of the curve. -/
theorem claim_mem {s t : SvmState} {a to : AccountView} {off : UInt64} (run : claim a to off s = .ok () t)
    (ha : a.toNat + 400 < 2 ^ 64) (ht : to.toNat + 88 < 2 ^ 64) (ho : off.toNat ≤ 200) :
    t.stackSp = s.stackSp ∧ t.unixTimestamp = s.unixTimestamp ∧ ∀ x : UInt64, ¬ (a.toNat + 72 ≤ x.toNat ∧ x.toNat < a.toNat + 80) →
      ¬ (to.toNat + 72 ≤ x.toNat ∧ x.toNat < to.toNat + 80) → ¬ (a.toNat + 88 + off.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 96 + off.toNat) →
      t.mem x = s.mem x := by
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have q0 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q1 : (to + ABI.accLamportsOffset).toNat = to.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have dp : (AccountView.dataPtr a).toNat = a.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have q2 : (a + (ABI.accDataOffset + off)).toNat = a.toNat + 88 + off.toNat := by
    rw [show a + (ABI.accDataOffset + off) = AccountView.dataPtr a + off from (UInt64.add_assoc ..).symm, u64_add_toNat_noWrap (by omega), dp]
  have q3 : (AccountView.dataPtr a + off).toNat = a.toNat + 88 + off.toNat := by rw [u64_add_toNat_noWrap (by omega), dp]
  unfold claim payOut at run
  svm_symexec run
  subst_vars
  refine ⟨rfl, rfl, fun x h0 h1 h2 => ?_⟩
  rw [out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega)]

/-- What both payouts do once the instruction is read: `off` is where the fees are kept. -/
theorem claim_core
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (h2 : 2 ≤ metas.length) (off : UInt64) {done post : SvmState} (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (hwr : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (run : claim (b.slotPtr 0) (b.slotPtr 1) off b.sPre = .ok () done)
    (far : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → post.mem x = done.mem x)
    (which : off = oCreatorFees ∨ off = oPadFees)
    {rent : Nat} (hr : 0 < rent) {s : State} (g : Good s) (sh : Shows c progId (metas[0]'(by omega)).key rent s) :
    ∃ t, step s (if off = oCreatorFees then .claimCreator else .claimPad) = some t ∧
      Shows c' progId (metas[0]'(by omega)).key rent t ∧
      (c'.acctOrEmpty (metas[1]'(by omega)).key).lamports.toNat + t.sol =
        (c.acctOrEmpty (metas[1]'(by omega)).key).lamports.toNat + s.sol ∧
      (∀ k a, k ≠ (metas[0]'(by omega)).key → c.accts k = some a →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧
          (k ≠ (metas[1]'(by omega)).key → a'.lamports = a.lamports)) ∧
      (∀ m, Notes c (metas[0]'(by omega)).key m → Notes c' (metas[0]'(by omega)).key m) := by
  have L0 : 0 < metas.length := by omega
  have L1 : 1 < metas.length := by omega
  have n0 := nd ⟨0, L0⟩
  have n1 := nd ⟨1, L1⟩
  have I0 := b.slot_info n0
  have I1 := b.slot_info n1
  dsimp only at I0 I1
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have hA' : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq hA
  rw [hA'] at I0
  unfold claim payOut at run
  svm_symexec run
  have bytes := I0.2.2.2.2.2.2.2.2.2
  have lam0 := I0.2.2.2.2.2.1
  have lam1 := I1.2.2.2.2.2.1
  have offN : off.toNat = 120 ∨ off.toNat = 128 := by rcases which with h | h <;> rw [h] <;> decide
  have feeW : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + off) = byteArrayReadU64 A.data off.toNat := by
    have := word_of_bytes (m := b.sPre) (p := AccountView.dataPtr (b.slotPtr 0)) (d := A.data) (o := off.toNat) (by omega)
      (by rw [dataPtr_toNat_of_lt (a := b.slotPtr 0) (by have := I0.2.1; omega)]; have := I0.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega) bytes
    rwa [UInt64.ofNat_toNat] at this
  rw [feeW] at hsub hadd hs₁ hs₂
  rw [lam0] at hsub hs₁
  rw [lam1] at hadd hs₂
  have w0 : metaIsWritable metas (metas[0]'L0).key = true := I0.2.2.2.2.2.2.2.2.1.mp hwr
  have w1 : metaIsWritable metas (metas[1]'L1).key = true := I1.2.2.2.2.2.2.2.2.1.mp hreq
  have cov := g.covered
  have feeLe : (byteArrayReadU64 A.data off.toNat).toNat ≤ s.sol := by
    rcases offN with h | h <;> rw [h] <;> omega
  obtain ⟨⟨A', hA'', oA', zA', lA', fz, by'⟩, pay, rest⟩ := pay_commit bounds h2 off (by omega) w0 w1 hA zA b nd
    (by omega) hadd hs₁ hs₂ (by assumption) far live
  rw [← com] at hA'' pay rest
  have keep64 : ∀ o, o + 8 ≤ 216 → (o + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ o) →
      byteArrayReadU64 A'.data o = byteArrayReadU64 A.data o := fun o h1 h2 =>
    u64_same fun i _ _ => by' i (by omega) (by omega)
  have vk : byteArrayReadPubkey A'.data 40 = byteArrayReadPubkey A.data 40 :=
    pubkey_same fun i _ _ => by' i (by omega) (by omega)
  have vne : byteArrayReadPubkey A.data 40 ≠ (metas[0]'L0).key := by
    intro h; rw [h, hA] at hv; cases hv; omega
  obtain ⟨v', hv', _, dv, _⟩ := rest _ v vne hv
  have b0 : byteArrayRead A'.data 0 = 1 := (by' 0 (by omega) (by omega)).trans bA
  have stg : ∀ a, c'.accts (metas[0]'L0).key = some a → More a.data s.pool s.cfg s.held s.taken := by
    intro a ha
    rw [hA''] at ha; cases ha
    exact (sh.more _ hA).same fun i h1 h2 => by' i (by omega) (by omega)
  have V : ∃ v, c'.accts (byteArrayReadPubkey A'.data 40) = some v ∧ v.data.size = 165 ∧ v.splAmount.toNat = s.vault :=
    ⟨v', by rw [vk]; exact hv', by rw [dv]; exact zv, by unfold ChainAcct.splAmount at av ⊢; rw [dv]; exact av⟩
  have notes : ∀ m, Notes c (metas[0]'L0).key m → Notes c' (metas[0]'L0).key m := by
    intro m n a ha
    rw [hA''] at ha; cases ha
    have M := n _ hA
    exact ⟨by rw [keep64 184 (by omega) (by omega)]; exact M.on, by rw [keep64 192 (by omega) (by omega)]; exact M.topSol,
      by rw [keep64 200 (by omega) (by omega)]; exact M.topTok, by rw [keep64 208 (by omega) (by omega)]; exact M.since⟩
  have z8 : (0 : UInt64).toNat = 0 := rfl
  rcases which with h | h
  · subst h
    have o120 : oCreatorFees.toNat = 120 := rfl
    rw [o120] at lA' fz by' keep64 pay
    have lt : s.creatorFees ≤ s.sol := by omega
    refine ⟨{ s with creatorFees := 0, sol := s.sol - s.creatorFees }, ?_, ⟨hr, stg, A', hA'', oA'.trans oA, zA', b0, ?_, ?_, ?_, ?_, ?_, V⟩, ?_, rest, notes⟩
    · simp only [ite_true, step, lt]
    · rw [keep64 104 (by omega) (by omega)]; exact vS
    · rw [keep64 112 (by omega) (by omega)]; exact vT
    · exact congrArg UInt64.toNat fz
    · rw [keep64 128 (by omega) (by omega)]; exact pF
    · change _ = rent + (s.sol - s.creatorFees); omega
    · change _ + (s.sol - s.creatorFees) = _; omega
  · subst h
    have o128 : oPadFees.toNat = 128 := rfl
    rw [o128] at lA' fz by' keep64 pay
    have lt : s.padFees ≤ s.sol := by omega
    refine ⟨{ s with padFees := 0, sol := s.sol - s.padFees }, ?_, ⟨hr, stg, A', hA'', oA'.trans oA, zA', b0, ?_, ?_, ?_, ?_, ?_, V⟩, ?_, rest, notes⟩
    · rw [show (if oPadFees = oCreatorFees then Op.claimCreator else Op.claimPad) = Op.claimPad from rfl]; simp only [step, lt, ite_true]
    · rw [keep64 104 (by omega) (by omega)]; exact vS
    · rw [keep64 112 (by omega) (by omega)]; exact vT
    · rw [keep64 120 (by omega) (by omega)]; exact cF
    · exact congrArg UInt64.toNat fz
    · change _ = rent + (s.sol - s.padFees); omega
    · change _ + (s.sol - s.padFees) = _; omega
/-- The platform's address. -/
def padKey : Pubkey := ⟨0x621f9cafe0b4eb7c, 0x2cd186b683bc2db3, 0xd9d482e82e6ec593, 0x3f50c370854e737d⟩

theorem byte0 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId n) (room : 1 ≤ ix.size) {op : UInt8}
    (opcode : byteArrayRead ix 0 = op) : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = op := by
  have h := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 room
  simpa only [TxSlotBundle.sPre, TxSlotBundle.specs, show (0 : UInt64) = UInt64.ofNat 0 from rfl, opcode] using h

/-- `claimCreator_whole`, said of a run of the program instead of a changed chain. -/
theorem claimCreator_of_run
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 3)
    {post : SvmState} (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t to, step s .claimCreator = some t ∧ Shows c' progId k rent t ∧
      to = byteArrayReadPubkey (c.acctOrEmpty k).data 72 ∧
      (c'.acctOrEmpty to).lamports.toNat + t.sol = (c.acctOrEmpty to).lamports.toNat + s.sol ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a →
        ∃ a', c'.accts k' = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ (k' ≠ to → a'.lamports = a.lamports))  ∧
      (∀ m, Notes c k m → Notes c' k m ∧ m.Pays s.pool (seen c.unixTimestamp)) := by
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
  simp only [show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl, show ((3 : UInt8) == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 2) (body := fun a0 pid _ _ => do
      requireCurve a0 pid
      let to ← AccountView.nextCursor a0
      requireKept a0 to oCreator
      claim a0 to oCreatorFees
      requireDay a0) hBranch
  unfold requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h2 : 2 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 17
  replace hBranch := b.bind_nextCursor (i := 0) (by omega) _ hBranch
  svm_symexec hBranch 5
  have k0 : (metas[0]'(by omega)).key = k := by
    rw [List.getElem?_eq_getElem (by omega)] at hk; exact Option.some.inj hk
  subst k0
  obtain ⟨_, m, hc, hd⟩ := (bind_ok_iff ..).mp hBranch
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  rw [show b.acct ⟨0, _⟩ = A from acctOrEmpty_eq hA] at a0 o01
  have h0 := a0.hi; have h1 := a1.hi; have d0 := a0.dp
  have o120 : oCreatorFees.toNat = 120 := rfl
  change claim (b.slotPtr 0) (b.slotPtr 1) oCreatorFees b.sPre = _ at hc
  obtain ⟨sp, clock, cm⟩ := claim_mem hc (by omega) (by omega) (by decide)
  obtain ⟨far, day⟩ := requireDay_ok hd (by rw [sp]; change _ < STACK_MEM_HI.toNat; decide) (by rw [sp]; exact Nat.le_refl _)
  obtain ⟨t, st, sh', pay, rest, notes⟩ := claim_core bounds b nd h2 oCreatorFees com live hreq hc far (Or.inl rfl) sh.rentPos g sh
  refine ⟨t, (metas[1]'(by omega)).key, by simpa using st, sh', ?_, pay, rest, fun μ n => ⟨notes μ n, ?_⟩⟩
  rotate_left
  · have M := n _ hA
    have at_ : ∀ i, 128 ≤ i → i + 8 ≤ 216 → m.readU64 (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i) = byteArrayReadU64 A.data i := fun i i1 i2 => by
      have e : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have q : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
        rw [u64_add_toNat_noWrap (by omega), d0, e]
      rw [← a0.word (by omega)]
      exact word_same (by omega) fun x _ _ => cm x (by omega) (by omega) (by omega)
    have st2 : m.readU8 (AccountView.dataPtr (b.slotPtr 0) + oStage) = stageByte s.pool := by
      have e : oStage.toNat = 2 := rfl
      have q : (AccountView.dataPtr (b.slotPtr 0) + oStage).toNat = (b.slotPtr 0).toNat + 88 + 2 := by rw [u64_add_toNat_noWrap (by omega), d0, e]
      exact (cm _ (by omega) (by omega) (by omega)).trans ((a0.bytes 2 (by omega)).trans (sh.more _ hA).stage)
    have := day μ s.pool ((congrArg UInt64.toNat (at_ 184 (by omega) (by omega))).trans M.on) ((congrArg UInt64.toNat (at_ 208 (by omega) (by omega))).trans M.since) st2
    rw [clock] at this
    exact this
  have I0 := b.slot_info (i := ⟨0, by omega⟩) (nd _)
  have I1 := b.slot_info (i := ⟨1, by omega⟩) (nd _)
  have hA' : b.acct ⟨0, by omega⟩ = A := acctOrEmpty_eq hA
  dsimp only at I0 I1
  rw [hA'] at I0
  have mx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rw [acctOrEmpty_eq hA]
  have := address_of_bytes (m := b.sPre) (p := AccountView.dataPtr (b.slotPtr 0)) (d := A.data) (o := 72) (by omega)
    (by rw [dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)]; omega) I0.2.2.2.2.2.2.2.2.2
  exact (I1.2.2.2.1.symm.trans hreq_4.symm).trans this

/-- Instruction 3, whole: the fees that wait for the creator go to the address the coin was launched from. -/
theorem claimCreator_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 3)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t to, step s .claimCreator = some t ∧ Shows c' progId k rent t ∧
      to = byteArrayReadPubkey (c.acctOrEmpty k).data 72 ∧
      (c'.acctOrEmpty to).lamports.toNat + t.sol = (c.acctOrEmpty to).lamports.toNat + s.sol ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a →
        ∃ a', c'.accts k' = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ (k' ≠ to → a'.lamports = a.lamports))  ∧
      (∀ m, Notes c k m → Notes c' k m ∧ m.Pays s.pool (seen c.unixTimestamp)) := by
  obtain ⟨_, run, com⟩ := (ChainWireEnv.of_execute (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup) exec changed).unpack
  exact claimCreator_of_run bounds nodup room opcode run com live g hk sh

/-- `claimPad_whole`, said of a run of the program instead of a changed chain. -/
theorem claimPad_of_run
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 4)
    {post : SvmState} (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t to, step s .claimPad = some t ∧ Shows c' progId k rent t ∧
      to = padKey ∧
      (c'.acctOrEmpty to).lamports.toNat + t.sol = (c.acctOrEmpty to).lamports.toNat + s.sol ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a →
        ∃ a', c'.accts k' = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ (k' ≠ to → a'.lamports = a.lamports))  ∧
      (∀ m, Notes c k m → Notes c' k m) := by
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
  simp only [show ((4 : UInt8) == 0) = false from rfl, show ((4 : UInt8) == 1) = false from rfl, show ((4 : UInt8) == 2) = false from rfl, show ((4 : UInt8) == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 2) (body := fun a0 pid _ _ => do
      requireCurve a0 pid
      let to ← AccountView.nextCursor a0
      requirePad to
      claim a0 to oPadFees) hBranch
  unfold requireCurve requirePad at hBranch
  svm_peel_prefix hBranch with b
  have h2 : 2 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 17
  replace hBranch := b.bind_nextCursor (i := 0) (by omega) _ hBranch
  svm_symexec hBranch 11
  have k0 : (metas[0]'(by omega)).key = k := by
    rw [List.getElem?_eq_getElem (by omega)] at hk; exact Option.some.inj hk
  subst k0
  obtain ⟨t, st, sh', pay, rest, notes⟩ := claim_core bounds b nd h2 oPadFees com live hreq hBranch (fun _ _ => rfl) (Or.inr rfl) sh.rentPos g sh
  refine ⟨t, (metas[1]'(by omega)).key, st, sh', ?_, pay, rest, notes⟩
  have I1 := b.slot_info (i := ⟨1, by omega⟩) (nd _)
  dsimp only at I1
  refine I1.2.2.2.1.symm.trans ?_
  unfold readPubkey padKey
  rw [← hreq_4.1.1.1, ← hreq_4.1.1.2, ← hreq_4.1.2, ← hreq_4.2, UInt64.add_zero]

/-- Instruction 4, whole: the platform's fees go to the platform's address, which is part of the program. -/
theorem claimPad_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 4)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t to, step s .claimPad = some t ∧ Shows c' progId k rent t ∧
      to = padKey ∧
      (c'.acctOrEmpty to).lamports.toNat + t.sol = (c.acctOrEmpty to).lamports.toNat + s.sol ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a →
        ∃ a', c'.accts k' = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ (k' ≠ to → a'.lamports = a.lamports))  ∧
      (∀ m, Notes c k m → Notes c' k m) := by
  obtain ⟨_, run, com⟩ := (ChainWireEnv.of_execute (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup) exec changed).unpack
  exact claimPad_of_run bounds nodup room opcode run com live g hk sh

end Promises.Whole
