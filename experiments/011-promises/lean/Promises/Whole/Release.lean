/- Instruction 7, held coins that come out, from the bytes of the transaction to the accounts on the chain. -/
import Promises.Whole.Held
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

theorem mayTake_state {cliff stop held taken coins now q : UInt64} {s t : SvmState} (run : mayTake cliff stop held taken coins now s = .ok q t) : t = s := by
  unfold mayTake at run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨f, s₁, hf, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp hf
  obtain ⟨_, run⟩ := SymExec.step_require rest
  obtain ⟨_, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨_, run⟩ := SymExec.step_require run
  exact (SymExec.step_final run).2

/-- What a release did, from the state in which the program knows the time. -/
theorem release_core
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (h7 : 7 ≤ metas.length) {post s₁ u : SvmState} (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (wr1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (hvault : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + oVault) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)))
    (tok : accKey b.sPre (b.slotPtr 6) = splTokenProgId)
    {now amt q : UInt64} {bump : UInt8} (hn : readNow b.sPre = .ok now s₁)
    (hm : mayTake (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCliff)) (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oStop))
      (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oHeld)) (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oTaken)) amt now s₁ = .ok q s₁)
    (hu : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5) (b.slotPtr 2) amt 6 tag (AccountView.keyPtr (b.slotPtr 1)) bump s₁ = .ok () u)
    (tail : post = u.writeU64 (AccountView.dataPtr (b.slotPtr 1) + oTaken) q)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId (metas[1]'(by omega)).key rent s)
    (facts : CoinFacts c (metas[3]'(by omega)).key) :
    ∃ t, step s (.release c.unixTimestamp.toNat amt.toNat) = some t ∧ Shows c' progId (metas[1]'(by omega)).key rent t ∧
      (c'.acctOrEmpty (metas[5]'(by omega)).key).splAmount.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).splAmount.toNat + amt.toNat ∧
      (∀ k a, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key → k ≠ (metas[4]'(by omega)).key →
        k ≠ (metas[5]'(by omega)).key → c.accts k = some a → c'.accts k = some a) ∧
      (∀ μ, Notes c (metas[1]'(by omega)).key μ → Notes c' (metas[1]'(by omega)).key μ) := by
  have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
  have hHi : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  obtain ⟨nowIs, _, _, sm⟩ := readNow_is hn (by rw [hEq]; decide) (by rw [hEq]; exact Nat.le_refl _)
  have asked := readNow_asks hn (by rw [hEq]; decide)
  have sp1 := asked.sp
  rw [hEq, hHi] at sp1
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have a4 := slot_at b nd (i := 4) (by omega)
  have a5 := slot_at b nd (i := 5) (by omega)
  have a6 := slot_at b nd (i := 6) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have o34 := slot_order bounds b nd (i := 3) (j := 4) (by omega) (by omega)
  have o45 := slot_order bounds b nd (i := 4) (j := 5) (by omega) (by omega)
  rw [show b.acct ⟨1, _⟩ = A from acctOrEmpty_eq hA] at o12
  have keyV : byteArrayReadPubkey A.data 40 = (metas[4]'(by omega)).key := by
    rw [← a1.address (o := 40) (by omega), ← a4.key]; exact hvault
  rw [keyV] at hv
  have acV : b.acct ⟨4, by omega⟩ = v := acctOrEmpty_eq hv
  have ne45 : (metas[4]'(by omega)).key ≠ (metas[5]'(by omega)).key :=
    b.key_ne (i := ⟨4, by omega⟩) (j := ⟨5, by omega⟩) (Fin.ne_of_val_ne (show (4:Nat) ≠ 5 by decide)) (nd _) (nd _)
  rw [acV] at a4
  have l1 := a1.lo; have l2 := a2.lo; have l3 := a3.lo; have l4 := a4.lo; have l5 := a5.lo; have l6 := a6.lo
  have h1 := a1.hi; have h2 := a2.hi; have h3 := a3.hi; have h4 := a4.hi; have h5 := a5.hi; have h6 := a6.hi
  have d1 := a1.dp; have d4 := a4.dp; have d5 := a5.dp
  have kp : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 → accKey s₁ (b.slotPtr i) = accKey b.sPre (b.slotPtr i) := by
    intro i i1 i2
    have c8 : ABI.accKeyOffset.toNat = 8 := rfl
    have : (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact address_same (by omega) fun x _ _ => sm x (by omega)
  have own : ∀ i (hi : i < metas.length), ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 → OwnRecord s₁ (b.slotPtr i) :=
    fun i hi i1 i2 => OwnRecord.of_header (OwnRecord.of_bundle b (i := ⟨i, hi⟩) (nd _)) asked.slots (by omega) fun x _ _ _ => sm x (by omega)
  have s64 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s₁.readU64 p = b.sPre.readU64 p := fun p p1 p2 =>
    word_same p2 fun x _ _ => sm x (by omega)
  have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have c8 : ABI.accKeyOffset.toNat = 8 := rfl
  have c40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have lenAt : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 →
      s₁.readU64 (b.slotPtr i + ABI.accDataLenOffset) = b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
    intro i i1 i2
    have : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact s64 _ (by omega) (by omega)
  have ctx : AgaveAuto.TransferContext s₁ (b.slotPtr 6) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5) (b.slotPtr 2) := by
    have q4 : (UInt64.ofNat v.data.size).toNat = v.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have q5 : (UInt64.ofNat (b.acct ⟨5, by omega⟩).data.size).toNat = (b.acct ⟨5, by omega⟩).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have e253 : (253 : UInt64).toNat = 253 := rfl
    have e8 : (8 : UInt64).toNat = 8 := rfl
    refine ⟨l6, by omega, (kp 6 l6 (by omega)).trans tok, l4, ?_, l5, ?_, l3, by omega, l2, by omega, ?_, ?_,
      own 4 (by omega) l4 (by omega), own 5 (by omega) l5 (by omega), own 2 (by omega) l2 (by omega)⟩
    · unfold Harness.readAccDataLen; rw [lenAt 4 l4 (by omega), a4.len, q4]; omega
    · unfold Harness.readAccDataLen; rw [lenAt 5 l5 (by omega), a5.len, q5]; omega
    · rw [kp 4 l4 (by omega), kp 5 l5 (by omega)]; unfold accKey; rw [a4.key, a5.key]; exact ne45
    · unfold spansDisjoint; omega
  have kp1 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 := u64_add_toNat_noWrap (by omega)
  have N := moved_signed (asked.hand.trans rfl) ⟨by omega, by omega⟩ ctx (by omega) (by omega) hu
  have at1 : ∀ o : UInt64, o.toNat ≤ 216 → (AccountView.dataPtr (b.slotPtr 1) + o).toNat = (b.slotPtr 1).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d1]
  have of_ : ∀ i, i < 217 → (UInt64.ofNat i).toNat = i := fun i h => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have rd : ∀ i, i + 8 ≤ 216 → s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat i) = byteArrayReadU64 A.data i := fun i h => by
    have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
    rw [s64 _ (by omega) (by rw [this, of_ i (by omega)]; omega)]
    exact a1.word (by omega)
  have M := sh.more _ hA
  have cl : (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCliff)).toNat = s.cfg.cliff := (congrArg UInt64.toNat (rd 144 (by omega))).trans M.cliff
  have st : (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oStop)).toNat = s.cfg.stop := (congrArg UInt64.toNat (rd 152 (by omega))).trans M.stop
  obtain ⟨_, pos, sum, within⟩ := Matches.mayTake_is_the_rule cl.symm st.symm (by rw [cl, st]; exact g.ok.dates) hm
  rw [show (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oTaken)).toNat = s.taken from (congrArg UInt64.toNat (rd 168 (by omega))).trans M.taken] at sum
  rw [show (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oHeld)).toNat = s.held from (congrArg UInt64.toNat (rd 160 (by omega))).trans M.held, sum, nowIs] at within
  have z5 : (b.acct ⟨5, by omega⟩).data.size = 165 := by
    have := size_of_len (a5.len) (by omega)
    rw [this, ← lenAt 5 l5 (by omega), N.dstLen]; rfl
  have hC := exists_of_size (c := c) (k := (metas[5]'(by omega)).key) (by rw [show (c.acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 from z5]; decide)
  have q1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q4 : (b.slotPtr 4 + ABI.accLamportsOffset).toNat = (b.slotPtr 4).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e109 : (109 : UInt64).toNat = 109 := rfl
  have t4 : (AccountView.dataPtr (b.slotPtr 4) + 64).toNat = (b.slotPtr 4).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), d4, e64]
  have t5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), d5, e64]
  have n4 : (AccountView.dataPtr (b.slotPtr 4) + 109).toNat = (b.slotPtr 4).toNat + 197 := by rw [u64_add_toNat_noWrap (by omega), d4, e109]
  have o4 : (AccountView.ownerPtr (b.slotPtr 4)).toNat = (b.slotPtr 4).toNat + 40 := u64_add_toNat_noWrap (by omega)
  have kp3 : (AccountView.keyPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 8 := u64_add_toNat_noWrap (by omega)
  have mint4 : byteArrayReadPubkey v.data 0 = (metas[3]'(by omega)).key := by
    rw [← a4.address (o := 0) (by omega), ← a3.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
      ← address_same (s := b.sPre) (t := s₁) (p := AccountView.keyPtr (b.slotPtr 3)) (by omega) fun x _ _ => sm x (by omega), ← N.srcMint]
    exact (address_same (by omega) fun x _ _ => (N.mem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sm x (by omega))).symm
  have H4 : Holds (metas[3]'(by omega)).key v :=
    ⟨a4.owner.symm.trans ((address_same (by omega) fun x _ _ => sm x (by omega)).symm.trans N.srcOwner), zv, mint4⟩
  have plain4 : s₁.readU32 (AccountView.dataPtr (b.slotPtr 4) + 109) = 0 :=
    (word32_same (by omega) fun x _ _ => sm x (by omega)).trans ((a4.word32 (o := 109) (by omega)).trans (facts.plain _ _ hv H4))
  have bal4 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64) = v.splAmount := a4.word (o := 64) (by omega)
  have bal5 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 5) + 64) = (c.acctOrEmpty (metas[5]'(by omega)).key).splAmount := a5.word (o := 64) (by omega)
  have Md := N.debit; have Ms := N.src; have Mt := N.dst
  rw [s64 _ (by omega) (by omega), bal4] at Md Ms
  rw [s64 _ (by omega) (by omega), bal5] at Mt
  have a168 := at1 oTaken (by decide)
  have c168 : oTaken.toNat = 168 := rfl
  have pm : ∀ x : UInt64, (x.toNat < (b.slotPtr 1).toNat + 256 ∨ (b.slotPtr 1).toNat + 264 ≤ x.toNat) → post.mem x = u.mem x := fun x hx => by
    rw [tail]; exact out _ _ _ _ (by omega) (by omega)
  have pu : ∀ p : UInt64, (b.slotPtr 1).toNat + 264 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → post.readU64 p = u.readU64 p := fun p p1 p2 =>
    word_same p2 fun x _ _ => pm x (by omega)
  have lam1 : post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = A.lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => (pm x (by omega)).trans ((N.mem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (sm x (by omega))), a1.lam]
  have rightsOf : ∀ i (hi : i < metas.length), SplTokenSpecs.accCallerWritable s₁ (b.slotPtr i) = true → metaIsWritable metas (metas[i]'hi).key = true :=
    fun i hi h => (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := s₁) (asked.rights.trans rfl) hi (b.hNonDup ⟨i, hi⟩ (nd _))).mp h
  obtain ⟨⟨A', hA', oA', zA', b0, lA', words, low, v', hv', zv', av'⟩, _, coinsIn, rest⟩ :=
    trade_back bounds b nd (f := 168) (e := 176) (by decide) (by decide) (by decide) (iv := 4) (ic := 5) (by omega) (by omega) (by omega) (post := post) live (a1.w.mp wr1)
      (rightsOf 4 (by omega) N.srcW) (rightsOf 5 (by omega) N.dstW)
      hA zA bA keyV hv zv hC z5
      (fun x x0 x1 x2 x3 xn x4 x5 x6 x7 => (pm x (by omega)).trans ((N.mem x x0 (by omega) (by omega) (by omega) (by omega)).trans (sm x x0)))
      (by rw [lam1]; exact live _ (a1.w.mp wr1) _ hA)
      (by rw [pu _ (by omega) (by omega), N.srcLam plain4]; exact s64 _ (by omega) (by omega))
      (by rw [pu _ (by omega) (by omega), N.dstLam plain4]; exact s64 _ (by omega) (by omega))
  rw [← com] at hA' hv' coinsIn rest
  have keep_ : ∀ i, i + 8 ≤ 216 → (i + 8 ≤ 168 ∨ 176 ≤ i) → byteArrayReadU64 A'.data i = byteArrayReadU64 A.data i := by
    intro i i1 i2
    have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
    rw [of_ i (by omega)] at this
    rw [words i (by omega), ← rd i i1]
    exact word_same (by omega) fun x _ _ => (pm x (by omega)).trans (N.mem x (by omega) (by omega) (by omega) (by omega) (by omega))
  have p168 : post.readU64 (AccountView.dataPtr (b.slotPtr 1) + oTaken) = q := by rw [tail]; exact readU64_writeU64_same' _ _ _
  refine ⟨{ s with taken := s.taken + amt.toNat, vault := s.vault - amt.toNat }, by unfold step; exact ite_eq_left ⟨pos, within⟩,
    ⟨sh.rentPos, ?_, A', hA', oA'.trans oA, zA', b0, ?_, ?_, ?_, ?_, ?_, v', hv', zv', ?_⟩, ?_, rest, ?_⟩
  · intro a ha
    rw [hA'] at ha; cases ha
    exact ⟨(low 2 (by omega) (by omega)).trans M.stage, (low 3 (by omega) (by omega)).trans M.graduates,
      by rw [keep_ _ (by omega) (by omega)]; exact M.fee, by rw [keep_ _ (by omega) (by omega)]; exact M.cliff,
      by rw [keep_ _ (by omega) (by omega)]; exact M.stop, by rw [keep_ _ (by omega) (by omega)]; exact M.held,
      by rw [words 168 (by omega)]; exact (congrArg UInt64.toNat p168).trans sum, by rw [keep_ _ (by omega) (by omega)]; exact M.v0,
      by rw [pubkey_same fun i _ _ => low i (by omega) (by omega), pubkey_same fun i _ _ => low i (by omega) (by omega)]; exact M.apart⟩
  · rw [keep_ _ (by omega) (by omega)]; exact vS
  · rw [keep_ _ (by omega) (by omega)]; exact vT
  · rw [keep_ _ (by omega) (by omega)]; exact cF
  · rw [keep_ _ (by omega) (by omega)]; exact pF
  · rw [lA', lam1]; exact lA
  · rw [av', pu _ (by omega) (by omega), Ms]; dsimp only; omega
  · rw [coinsIn, pu _ (by omega) (by omega), Mt]
  · intro μ n a ha
    rw [hA'] at ha; cases ha
    have m := n _ hA
    exact ⟨by rw [keep_ _ (by omega) (by omega)]; exact m.on, by rw [keep_ _ (by omega) (by omega)]; exact m.topSol,
      by rw [keep_ _ (by omega) (by omega)]; exact m.topTok, by rw [keep_ _ (by omega) (by omega)]; exact m.since⟩

/-- `release_whole`, said of a run of the program instead of a changed chain. -/
theorem release_of_run
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 7)
    {post : SvmState} (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    (coin : Coin c k) :
    ∃ t vault coins, step s (.release c.unixTimestamp.toNat (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      byteArrayReadPubkey (c.acctOrEmpty k).data 72 ∈ signers ∧
      (metas[4]?).map TxAccMeta.key = some vault ∧ (metas[5]?).map TxAccMeta.key = some coins ∧
      (c'.acctOrEmpty coins).splAmount.toNat = (c.acctOrEmpty coins).splAmount.toNat + (byteArrayReadU64 ix 1).toNat ∧
      (∀ k' a, k' ≠ byteArrayReadPubkey (c.acctOrEmpty k).data 72 → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k μ) := by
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
  simp only [show ((7 : UInt8) == 0) = false from rfl, show ((7 : UInt8) == 1) = false from rfl, show ((7 : UInt8) == 2) = false from rfl,
    show ((7 : UInt8) == 3) = false from rfl, show ((7 : UInt8) == 4) = false from rfl, show ((7 : UInt8) == 5) = false from rfl,
    show ((7 : UInt8) == 6) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 7) (body := fun a0 pid p l => release a0 pid p l) hBranch
  unfold release requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h7 : 7 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch
  rw [show accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 from rfl, show accPtr ACC_MEM_LO b.specs 1 = b.slotPtr 1 from rfl,
    show accPtr ACC_MEM_LO b.specs 2 = b.slotPtr 2 from rfl, show accPtr ACC_MEM_LO b.specs 3 = b.slotPtr 3 from rfl,
    show accPtr ACC_MEM_LO b.specs 4 = b.slotPtr 4 from rfl, show accPtr ACC_MEM_LO b.specs 5 = b.slotPtr 5 from rfl,
    show accPtr ACC_MEM_LO b.specs 6 = b.slotPtr 6 from rfl] at *
  obtain ⟨now, s₁, hn, rest⟩ := (bind_ok_iff ..).mp hBranch
  clear hBranch
  svm_symexec rest 5
  obtain ⟨q, sq, hm, rest⟩ := (bind_ok_iff ..).mp rest
  have same := mayTake_state hm
  subst same
  obtain ⟨bump, _, hb, rest⟩ := (bind_ok_iff ..).mp rest
  cases hb
  obtain ⟨_, u, hu, tail⟩ := (bind_ok_iff ..).mp rest
  clear rest
  have tail : AccountView.writeDataU64 (b.slotPtr 1) oTaken q u = .ok () post := tail
  svm_symexec tail
  have k1 := key_at (by omega) hk
  subst k1
  have sz : ix.size = 9 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  obtain ⟨_, _, _, sm⟩ := readNow_is hn (by rw [show b.sPre.stackSp = STACK_MEM_HI from rfl]; decide) (Nat.le_refl _)
  have P : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat ∧ (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat + ix.size + 32 < 2 ^ 64 := ix_ptr bounds
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have am : sq.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := by
    have p1 : (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1).toNat = (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat + 1 := u64_add_toNat_noWrap (by omega)
    rw [← ix_word bounds b (o := 1) (by omega)]
    exact word_same (by omega) fun x _ _ => sm x (by omega)
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have ck : byteArrayReadPubkey A.data 72 = (metas[0]'(by omega)).key := by
    rw [← a1.address (o := 72) (by omega), ← a0.key]; exact hreq_4
  have mk : byteArrayReadPubkey A.data 8 = (metas[3]'(by omega)).key := by
    rw [← a1.address (o := 8) (by omega), ← a3.key]; exact hreq_5
  unfold Coin at coin
  rw [acctOrEmpty_eq hA, mk] at coin
  simp only [dataW] at hm hu₁
  obtain ⟨t, st, sh', more, rest, notes⟩ := release_core bounds b nd h7 com live hreq hreq_6 htokProg hn hm hu hu₁ g sh coin
  simp only [am] at st more
  rw [acctOrEmpty_eq hA, ck]
  exact ⟨t, _, _, st, sh', a0.signed.mp h_sig_0, at_key (by omega), at_key (by omega), more, rest, notes⟩

/-- Instruction 7, whole. If the network accepts a release and something changed, then the change is exactly the release of
the rules, at the time of the chain's clock: never before the cliff, never more than has come free, signed by the creator
that the account names, and into the coin account in place 5. -/
theorem release_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 7)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    (coin : Coin c k) :
    ∃ t vault coins, step s (.release c.unixTimestamp.toNat (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      byteArrayReadPubkey (c.acctOrEmpty k).data 72 ∈ signers ∧
      (metas[4]?).map TxAccMeta.key = some vault ∧ (metas[5]?).map TxAccMeta.key = some coins ∧
      (c'.acctOrEmpty coins).splAmount.toNat = (c.acctOrEmpty coins).splAmount.toNat + (byteArrayReadU64 ix 1).toNat ∧
      (∀ k' a, k' ≠ byteArrayReadPubkey (c.acctOrEmpty k).data 72 → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k μ) := by
  obtain ⟨_, run, com⟩ := (ChainWireEnv.of_execute (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup) exec changed).unpack
  exact release_of_run bounds nodup room opcode run com live g hk sh coin

end Promises.Whole
