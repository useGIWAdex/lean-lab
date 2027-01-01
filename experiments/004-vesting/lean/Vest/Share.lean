/- Instruction 1, whole: what the owner took out after an accepted withdrawal, and what stayed. -/
import Vest.Draw
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vest
open Vest.Program
set_option maxHeartbeats 2000000

/-- What the vesting account says: `total` coins open evenly from `start` to `stop`, and the owner has taken `taken` of them. -/
structure Book where
  start : UInt64
  stop : UInt64
  total : UInt64
  taken : UInt64
  owner : Pubkey
  vault : Pubkey

/-- What the rule gives at `now`. -/
def Book.free (B : Book) (now : UInt64) : Nat := Rules.unlocked B.start.toNat B.stop.toNat B.total.toNat now.toNat

/-- Chain `c` has a vesting account at `k` that says `B`. `v` is its vault: a token account that belongs to `authority`,
that nobody else may spend from, and that holds at least what has not been taken yet. -/
structure Vesting (c : Chain) (progId k : Pubkey) (B : Book) (authority : Pubkey) (v : ChainAcct) : Prop where
  book : ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = 136 ∧ byteArrayRead a.data 0 = 1 ∧
    byteArrayReadPubkey a.data 40 = B.vault ∧ byteArrayReadPubkey a.data 72 = B.owner ∧
    byteArrayReadU64 a.data 104 = B.start ∧ byteArrayReadU64 a.data 112 = B.stop ∧
    byteArrayReadU64 a.data 120 = B.total ∧ byteArrayReadU64 a.data 128 = B.taken
  coins : c.accts B.vault = some v ∧ v.data.size = 165
  owned : byteArrayReadPubkey v.data 32 = authority ∧ byteArrayReadU32 v.data 72 = 0 ∧ byteArrayReadU32 v.data 109 = 0
  backed : B.total.toNat ≤ v.splAmount.toNat + B.taken.toNat

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Where the instruction data begins. The program's own address follows it. -/
theorem ix_ptr (bounds : AgaveTxBounds c metas signers ix) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := by
  have hNoWrap := bounds.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  omega

theorem slot_size (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) {i : Nat} (h : i < metas.length)
    {n : UInt64} (e : b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) = n) : (b.acct ⟨i, h⟩).data.size = n.toNat := by
  have S := slot_at b nd h
  have := S.hi
  rw [S.len] at e
  have := congrArg UInt64.toNat e
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this

/-- Two accounts of a transaction don't share a byte. -/
theorem apart (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (ne : j ≠ i) {x : UInt64} (x1 : (b.slotPtr j).toNat ≤ x.toNat)
    (x2 : x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size) :
    ¬ ((b.slotPtr i).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size) := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := slot_order bounds b nd h hi; omega
  · have := slot_order bounds b nd h hj; omega
end

/-- An accepted instruction about the vesting account `k` is a withdrawal, signed by its owner. The time has come, and
everything taken so far, this withdrawal included, is at most what the rule gives now. The vault has exactly that many
coins less and the receiver exactly that many more. No other account on the chain changed. -/
theorem takes_its_share
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k authority : Pubkey} {B : Book} {v : ChainAcct} (L : Vesting c progId k B authority v)
    (hk : (metas[0]?).map TxAccMeta.key = some k) :
    byteArrayRead ix 0 = 1 ∧ ix.size = 9 ∧
    ∃ taken v' receiver,
      0 < (byteArrayReadU64 ix 1).toNat ∧ B.owner ∈ signers ∧ B.start.toNat ≤ c.unixTimestamp.toNat ∧
      taken.toNat = B.taken.toNat + (byteArrayReadU64 ix 1).toNat ∧ taken.toNat ≤ B.free c.unixTimestamp ∧
      v'.splAmount.toNat + (byteArrayReadU64 ix 1).toNat = v.splAmount.toNat ∧
      (metas[4]?).map TxAccMeta.key = some receiver ∧
      (c'.acctOrEmpty receiver).splAmount.toNat = (c.acctOrEmpty receiver).splAmount.toNat + (byteArrayReadU64 ix 1).toNat ∧
      Vesting c' progId k { B with taken := taken } authority v' ∧
      (∀ k' a, k' ≠ k → k' ≠ B.vault → k' ≠ receiver → c.accts k' = some a → c'.accts k' = some a) := by
  have L0 : 0 < metas.length := by
    cases metas with
    | nil => cases hk
    | cons => simp
  have k0 := key_at L0 hk
  subst k0
  obtain ⟨A, hA, oA, zA, bA, vA, wA, a104, a112, a120, a128⟩ := L.book
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  have nd : ∀ j, b.nonDup j = true := fun _ => rfl
  have hA' : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq hA
  have S0 := slot_at b nd L0
  rw [hA'] at S0
  have b0 : b.sPre.readU8 (b.slotPtr 0 + (ABI.accDataOffset + 0)) = 1 := by
    have := S0.bytes 0 (by omega)
    rw [bA] at this; rw [← this, ← UInt64.add_assoc]; rfl
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  subst com
  svm_peel_prefix run with b
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 4) (body := create) hBranch
    unfold create at hBranch
    svm_peel_prefix hBranch with b
    svm_symexec hBranch 12
    exact absurd (b0.symm.trans hreq) (by decide)
  split at hBranch
  · rename_i _ op
    replace hBranch := wrapPrefix b (k := 7) (body := withdraw) hBranch
    svm_peel_prefix hBranch with b
    have L7 : 7 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
    have P := ix_ptr bounds
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
    have len9 : UInt64.ofNat ix.size = 9 := by
      have run := hBranch
      unfold withdraw at run
      exact eq_of_beq (SymExec.step_require run).1
    have sz : ix.size = 9 := by
      have := congrArg UInt64.toNat len9
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    have p1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1).toNat = (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 :=
      u64_add_toNat_noWrap (by omega)
    have W := withdraw_facts (ptr := b.ixSlice.ptr) (len := b.ixSlice.len) bounds b L7 nd (by change _ ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1).toNat; omega)
      (by change (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1).toNat + 8 ≤ _; omega) hBranch
    have am : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := ix_word bounds b (o := 1) (by omega)
    change b.sPre.readU64 (b.ixSlice.ptr + 1) = _ at am
    dsimp only at W
    rw [am] at W
    obtain ⟨_, z0, z3, z4, own, vau, sig, wr0, wr3, wr4, ⟨q, pos, late, sum, free, tk⟩, vAmt, rAmt, vLam, rLam, del, pln, _, _, mem⟩ := W
    have code : byteArrayRead ix 0 = 1 := by
      have h := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
      rw [← h]; exact eq_of_beq op
    have s3 := slot_size b nd (i := 3) (by omega) z3
    have s4 := slot_size b nd (i := 4) (by omega) z4
    have s0 := slot_size b nd (i := 0) (by omega) z0
    -- the vault and the owner are the ones that the vesting account names
    have v3 : (metas[3]'(by omega)).key = B.vault := by rw [← vau, ← vA]; exact S0.address (o := 40) (by omega)
    have o1 : (metas[1]'(by omega)).key = B.owner := by rw [← own, ← wA]; exact S0.address (o := 72) (by omega)
    have cv := L.coins.1
    rw [← v3] at cv
    have at3 : b.acct ⟨3, by omega⟩ = v := acctOrEmpty_eq cv
    have S3 := slot_at b nd (i := 3) (by omega)
    rw [at3] at S3
    have S4 := slot_at b nd (i := 4) (by omega)
    have vz := L.coins.2
    have hR := exists_of_size (c := c) (k := (metas[4]'(by omega)).key) (by rw [show (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = 165 from s4]; decide)
    have e165 : (165 : UInt64).toNat = 165 := rfl
    have e136 : (136 : UInt64).toNat = 136 := rfl
    have l0 := S0.lo; have l3 := S3.lo; have l4 := S4.lo
    have h0 := S0.hi; have h3 := S3.hi; have h4 := S4.hi
    have d0 := S0.dp; have d3 := S3.dp; have d4 := S4.dp
    have o03 := slot_order bounds b nd (i := 0) (j := 3) (by omega) (by omega)
    have o34 := slot_order bounds b nd (i := 3) (j := 4) (by omega) (by omega)
    have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
    have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by omega)
    have elsewhere : ∀ (κ : Pubkey) (X : ChainAcct), κ ≠ (metas[0]'L0).key → κ ≠ B.vault → κ ≠ (metas[4]'(by omega)).key → c.accts κ = some X →
        (commitTx c metas signers post).accts κ = some X := by
      intro κ X n0 n3 n4 hX
      refine same_back bounds b nd hX live fun j hj e x x1 x2 => ?_
      have at_ : b.acct ⟨j, hj⟩ = X := by subst e; exact acctOrEmpty_eq hX
      have a0 := apart bounds b nd (i := 0) (j := j) (by omega) hj (by rintro rfl; exact n0 e.symm) (x := x) (by omega) (by rw [at_]; omega)
      have a3 := apart bounds b nd (i := 3) (j := j) (by omega) hj (by rintro rfl; exact n3 (e.symm.trans v3)) (x := x) (by omega) (by rw [at_]; omega)
      have a4 := apart bounds b nd (i := 4) (j := j) (by omega) hj (by rintro rfl; exact n4 e.symm) (x := x) (by omega) (by rw [at_]; omega)
      have := (slot_at b nd hj).lo
      exact mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    -- the vesting account, read back
    have keep0 : ∀ x : UInt64, (b.slotPtr 0).toNat ≤ x.toNat → x.toNat < (b.slotPtr 0).toNat + 216 → post.mem x = b.sPre.mem x := fun x x1 x2 =>
      mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨A', hA2, oA2, zA2, _, by0, wd0⟩ := slot_back bounds b nd (i := 0) (by omega) hA wr0 (post := post)
      (fun x x1 x2 => keep0 x (by omega) (by omega)) (fun x x1 x2 => keep0 x (by omega) (by omega))
      (by rw [word_same (s := b.sPre) (by omega) fun x x1 x2 => keep0 x (by omega) (by omega), S0.lam]; exact live _ wr0 A hA)
    have same0 : ∀ o, o < 128 → byteArrayRead A'.data o = byteArrayRead A.data o := fun o ho => by
      have e : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat o).toNat = (b.slotPtr 0).toNat + 88 + o := by
        have : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), this, d0]
      rw [← by0 o (by omega), ← S0.bytes o (by omega)]
      exact keep0 _ (by omega) (by omega)
    -- the vault, read back
    have keep3 : ∀ x : UInt64, (b.slotPtr 3).toNat ≤ x.toNat → x.toNat < (b.slotPtr 3).toNat + 152 →
        ¬ ((b.slotPtr 3).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 80) → post.mem x = b.sPre.mem x := fun x x1 x2 x3 =>
      mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have pl0 := S3.word32 (o := 109) (by omega)
    have dl0 := S3.word32 (o := 72) (by omega)
    rw [L.owned.2.2] at pl0
    rw [L.owned.2.1] at dl0
    obtain ⟨v', hv2, ov2, zv2, _, by3, wd3⟩ := slot_back bounds b nd (i := 3) (by omega) cv wr3 (post := post)
      (fun x x1 x2 => keep3 x (by omega) (by omega) (by omega)) (fun x x1 x2 => keep3 x (by omega) (by omega) (by omega))
      (by rw [vLam pl0, S3.lam]; exact live _ wr3 v cv)
    have same3 : ∀ o, o < 64 → byteArrayRead v'.data o = byteArrayRead v.data o := fun o ho => by
      have e : (AccountView.dataPtr (b.slotPtr 3) + UInt64.ofNat o).toNat = (b.slotPtr 3).toNat + 88 + o := by
        have : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), this, d3]
      rw [← by3 o (by omega), ← S3.bytes o (by omega)]
      exact keep3 _ (by omega) (by omega) (by omega)
    have amt3 : v'.splAmount.toNat + (byteArrayReadU64 ix 1).toNat = v.splAmount.toNat := by
      have w1 := wd3 64 (by omega)
      have w0 := S3.word (o := 64) (by omega)
      change (byteArrayReadU64 v'.data 64).toNat + _ = (byteArrayReadU64 v.data 64).toNat
      rw [w1, ← w0]; exact vAmt
    -- the receiver, read back
    have keep4 : ∀ x : UInt64, (b.slotPtr 4).toNat ≤ x.toNat → x.toNat < (b.slotPtr 4).toNat + 152 →
        ¬ ((b.slotPtr 4).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 80) → post.mem x = b.sPre.mem x := fun x x1 x2 x3 =>
      mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨r', hr2, _, zr2, _, _, wd4⟩ := slot_back bounds b nd (i := 4) (by omega) hR wr4 (post := post)
      (fun x x1 x2 => keep4 x (by omega) (by omega) (by omega)) (fun x x1 x2 => keep4 x (by omega) (by omega) (by omega))
      (by
        intro z
        rw [z, S4.lam] at rLam
        exact live _ wr4 _ hR (UInt64.toNat_inj.mp (Nat.le_zero.mp rLam)))
    refine ⟨code, sz, q, v', _, pos, o1 ▸ sig, ?_, ?_, ?_, amt3, at_key (by omega), ?_, ⟨⟨A', hA2, oA2.trans oA, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨v3 ▸ hv2, by omega⟩, ⟨?_, ?_, ?_⟩, ?_⟩, elsewhere⟩
    · rw [← a104, ← S0.word (o := 104) (by omega)]; exact late
    · rw [← a128, ← S0.word (o := 128) (by omega)]; exact sum
    · unfold Book.free
      rw [← a104, ← a112, ← a120, ← S0.word (o := 104) (by omega), ← S0.word (o := 112) (by omega), ← S0.word (o := 120) (by omega)]
      exact free
    · rw [acctOrEmpty_eq hr2]
      have w1 := wd4 64 (by rw [show (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = 165 from s4]; omega)
      have w0 := S4.word (o := 64) (by omega)
      change (byteArrayReadU64 r'.data 64).toNat = (byteArrayReadU64 (b.acct ⟨4, by omega⟩).data 64).toNat + _
      rw [w1, ← w0]; exact rAmt.symm
    · exact (same0 0 (by omega)).trans bA
    · exact (pubkey_same fun i _ _ => same0 i (by omega)).trans vA
    · exact (pubkey_same fun i _ _ => same0 i (by omega)).trans wA
    · exact (u64_same fun i _ _ => same0 i (by omega)).trans a104
    · exact (u64_same fun i _ _ => same0 i (by omega)).trans a112
    · exact (u64_same fun i _ _ => same0 i (by omega)).trans a120
    · exact (wd0 128 (by omega)).trans tk
    · exact (pubkey_same fun i _ _ => same3 i (by omega)).trans L.owned.1
    · rw [← word32_of_bytes (m := post) (p := AccountView.dataPtr (b.slotPtr 3)) (o := 72) (by omega) (by omega) fun i hi => by3 i (by omega)]
      exact del dl0
    · rw [← word32_of_bytes (m := post) (p := AccountView.dataPtr (b.slotPtr 3)) (o := 109) (by omega) (by omega) fun i hi => by3 i (by omega)]
      exact pln.trans pl0
    · have := L.backed
      change B.total.toNat ≤ v'.splAmount.toNat + q.toNat
      have sum' : q.toNat = B.taken.toNat + (byteArrayReadU64 ix 1).toNat := by rw [← a128, ← S0.word (o := 128) (by omega)]; exact sum
      omega
  · cases hBranch
end Vest
