/- The whole program: nothing it accepts lets more coins out than the time passed gives. -/
import Vest.Share
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vest
open Vest.Program
set_option maxHeartbeats 2000000

/-- What we assume about the vault's authority, an address derived from the vesting account `k` with SHA-256. `first` is the
vesting account that the transaction is about. -/
structure Derived (progId k authority first : Pubkey) (signers : List Pubkey) : Prop where
  /-- nobody signs for it with a key -/
  noKey : authority ∉ signers
  /-- this transaction does not bring another vesting account whose derived address is the same -/
  noTwin : ∀ bump, pdaDerive (pda3SeedsBytes tag first bump) (pubkeyToBytes progId) = pubkeyToBytes authority → first = k

/-- An accepted instruction about another vesting account, or about a new one: this one is the same, and its vault has
no fewer coins. -/
theorem same_elsewhere
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k authority : Pubkey} {B : Book} {v : ChainAcct} (L : Vesting c progId k B authority v)
    (L0 : 0 < metas.length) (D : Derived progId k authority (metas[0]'L0).key signers) (other : (metas[0]'L0).key ≠ k) :
    ∃ v', Vesting c' progId k B authority v' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat := by
  obtain ⟨A, hA, oA, zA, rest⟩ := L.book
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  have nd : ∀ j, b.nonDup j = true := fun _ => rfl
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  subst com
  have vz := L.coins.2
  -- an account of 136 bytes in place 0 is not the vault
  have far : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 136 → B.vault ≠ (metas[0]'L0).key := by
    intro h e
    have S := slot_at b nd L0
    have cv := L.coins.1
    rw [e] at cv
    have at0 : b.acct ⟨0, L0⟩ = v := acctOrEmpty_eq cv
    rw [S.len, at0, vz] at h
    exact absurd h (by decide)
  have easy : (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 136 ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 224) →
        post.mem x = b.sPre.mem x) →
      ∃ v', Vesting (commitTx c metas signers post) progId k B authority v' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat := by
    rintro ⟨z, mem⟩
    exact ⟨v, ⟨⟨A, others_same bounds b nd L0 mem live other.symm hA, oA, zA, rest⟩,
      ⟨others_same bounds b nd L0 mem live (far z) L.coins.1, vz⟩, L.owned, L.backed⟩, Nat.le_refl _⟩
  svm_peel_prefix run with b
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 4) (body := create) hBranch
    svm_peel_prefix hBranch with b
    exact easy (create_writes b L0 nd hBranch)
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 7) (body := withdraw) hBranch
    svm_peel_prefix hBranch with b
    have L7 : 7 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
    have P := ix_ptr bounds
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
    have sz : ix.size = 9 := by
      have run := hBranch
      unfold withdraw at run
      have : (UInt64.ofNat ix.size).toNat = (9 : UInt64).toNat := congrArg UInt64.toNat (eq_of_beq (SymExec.step_require run).1)
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    have p1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1).toNat = (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + 1 :=
      u64_add_toNat_noWrap (by omega)
    obtain ⟨_, z0, z3, z4, _, _, _, _, _, wr, _, _, sum, _, lam, _, _, who, der, mem⟩ :=
      withdraw_facts (ptr := b.ixSlice.ptr) (len := b.ixSlice.len) bounds b L7 nd (by change _ ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1).toNat; omega)
      (by change (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 1).toNat + 8 ≤ _; omega) hBranch
    have s3 := slot_size b nd (i := 3) (by omega) z3
    have s4 := slot_size b nd (i := 4) (by omega) z4
    have s0 := slot_size b nd (i := 0) (by omega) z0
    have e136 : (136 : UInt64).toNat = 136 := rfl
    have atk : ∀ (i : Nat) (h : i < metas.length) (κ : Pubkey) (X : ChainAcct), c.accts κ = some X → (metas[i]'h).key = κ → b.acct ⟨i, h⟩ = X :=
      fun i h κ X hX e => by subst e; exact acctOrEmpty_eq hX
    have e165 : (165 : UInt64).toNat = 165 := rfl
    -- an account in another place than 3 and 4 is the same
    have elsewhere : ∀ (κ : Pubkey) (X : ChainAcct), c.accts κ = some X → κ ≠ (metas[0]'L0).key → κ ≠ (metas[3]'(by omega)).key → κ ≠ (metas[4]'(by omega)).key →
        (commitTx c metas signers post).accts κ = some X := by
      intro κ X hX n0 n3 n4
      refine same_back bounds b nd hX live fun j hj e x x1 x2 => ?_
      have at_ := atk j hj κ X hX e
      have j3 : j ≠ 3 := by rintro rfl; exact n3 e.symm
      have j4 : j ≠ 4 := by rintro rfl; exact n4 e.symm
      have a3 := apart bounds b nd (i := 3) (j := j) (by omega) hj j3 (x := x) (by omega) (by rw [at_]; omega)
      have a4 := apart bounds b nd (i := 4) (j := j) (by omega) hj j4 (x := x) (by omega) (by rw [at_]; omega)
      have a0 := apart bounds b nd (i := 0) (j := j) (by omega) hj (by rintro rfl; exact n0 e.symm) (x := x) (by omega) (by rw [at_]; omega)
      have := (slot_at b nd hj).lo
      exact mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    -- the vesting account itself is not one of the two token accounts
    have n3 : k ≠ (metas[3]'(by omega)).key := fun e => by
      rw [atk 3 (by omega) k A hA e.symm, zA] at s3; exact absurd s3 (by decide)
    have n4 : k ≠ (metas[4]'(by omega)).key := fun e => by
      rw [atk 4 (by omega) k A hA e.symm, zA] at s4; exact absurd s4 (by decide)
    have lock' := elsewhere k A hA other.symm n3 n4
    have v0 := far z0
    -- the coins do not leave our vault: only this account's address may move them
    have v3 : B.vault ≠ (metas[3]'(by omega)).key := fun e => by
      have S := slot_at b nd (i := 3) (by omega)
      rw [atk 3 (by omega) B.vault v L.coins.1 e.symm] at S
      have own := S.address (o := 32) (by omega)
      have del := S.word32 (o := 72) (by omega)
      rw [L.owned.1] at own
      rw [L.owned.2.1] at del
      have a5 : (metas[5]'(by omega)).key = authority := by
        rcases who with h | h
        · exact h.symm.trans own
        · exact absurd (del.symm.trans h) (by decide)
      rw [a5] at der
      obtain ⟨bump, h⟩ := der D.noKey
      exact other (D.noTwin bump h)
    by_cases v4 : B.vault = (metas[4]'(by omega)).key
    · -- somebody withdrew into our vault
      have cv := L.coins.1
      rw [v4] at cv
      have S := slot_at b nd (i := 4) (by omega)
      have at4 := atk 4 (by omega) B.vault v L.coins.1 v4.symm
      rw [at4] at S
      have S4 := S.hi
      have lo4 := S.lo
      have dp := S.dp
      have keep : ∀ x : UInt64, (b.slotPtr 4).toNat ≤ x.toNat → x.toNat < (b.slotPtr 4).toNat + 253 →
          ¬ ((b.slotPtr 4).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 80) →
          ¬ ((b.slotPtr 4).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 160) → post.mem x = b.sPre.mem x := fun x x1 x2 y1 y2 => by
        have a3 := apart bounds b nd (i := 3) (j := 4) (by omega) (by omega) (by decide) (x := x) x1 (by rw [at4]; omega)
        have a0 := apart bounds b nd (i := 0) (j := 4) (by omega) (by omega) (by decide) (x := x) x1 (by rw [at4]; omega)
        exact mem x (by omega) (by omega) (by omega) (by omega) y1 y2
      have alive : post.readU64 (b.slotPtr 4 + ABI.accLamportsOffset) ≠ 0 := by
        intro z
        rw [z, S.lam] at lam
        have := live _ wr v cv
        exact this (UInt64.toNat_inj.mp (Nat.le_zero.mp lam))
      obtain ⟨v', hv', _, zv', _, bytes', words'⟩ := slot_back bounds b nd (i := 4) (by omega) cv wr
        (fun x x1 x2 => keep x (by omega) (by omega) (by omega) (by omega))
        (fun x x1 x2 => keep x (by omega) (by omega) (by omega) (by omega)) alive
      have byte : ∀ o, o < 165 → ¬ (64 ≤ o ∧ o < 72) → byteArrayRead v'.data o = byteArrayRead v.data o := fun o h1 h2 => by
        have e : (AccountView.dataPtr (b.slotPtr 4) + UInt64.ofNat o).toNat = (b.slotPtr 4).toNat + 88 + o := by
          have : (UInt64.ofNat o).toNat = o := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by omega), this, dp]
        rw [← bytes' o (by omega), ← S.bytes o (by omega)]
        exact keep _ (by omega) (by omega) (by omega) (by omega)
      have more : v.splAmount.toNat ≤ v'.splAmount.toNat := by
        have w1 := words' 64 (by omega)
        have w0 := S.word (o := 64) (by omega)
        change (byteArrayReadU64 v.data 64).toNat ≤ (byteArrayReadU64 v'.data 64).toNat
        rw [w1, ← w0]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sum)
      refine ⟨v', ⟨⟨A, lock', oA, zA, rest⟩, ⟨by rw [v4]; exact hv', by omega⟩, ⟨?_, ?_, ?_⟩, Nat.le_trans L.backed (Nat.add_le_add_right more _)⟩, more⟩
      · exact (pubkey_same fun i _ _ => byte i (by omega) (by omega)).trans L.owned.1
      · exact (u32_same fun i _ _ => byte i (by omega) (by omega)).trans L.owned.2.1
      · exact (u32_same fun i _ _ => byte i (by omega) (by omega)).trans L.owned.2.2
    · exact ⟨v, ⟨⟨A, lock', oA, zA, rest⟩, ⟨elsewhere B.vault v L.coins.1 v0 v3 v4, vz⟩, L.owned, L.backed⟩, Nat.le_refl _⟩
  · cases hBranch

/-- A transaction to the program at `progId` that turns the chain `c` into `c'`. -/
structure Accepted (c c' : Chain) (progId k authority : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  /-- it fits the network's limits -/
  bounds : AgaveTxBounds c metas signers ix
  /-- no account is listed twice -/
  once : (metas.map TxAccMeta.key).Nodup
  /-- the accounts it may write hold some lamports, as every account on the network does -/
  live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
  /-- the network runs the program, with the framework's model of the token program -/
  exec : executeChainTxn c progId entrypoint metas signers ix = c'
  /-- at least one account is listed, and SHA-256 and the signers are as `Derived` says -/
  some_ : 0 < metas.length
  derived : Derived progId k authority (metas[0]'some_).key signers

/-- Whatever the network accepts, whoever signs it and whichever vesting account it is about. The dates, the total, the
owner and the vault of this account stay. What the owner has taken out stays too, or it grows, and then the time passed
gives all of it. What has not been taken is in the vault. -/
theorem never_too_much
    {c c' : Chain} {progId k authority : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (tx : Accepted c c' progId k authority metas signers ix)
    {B : Book} {v : ChainAcct} (L : Vesting c progId k B authority v) :
    ∃ taken v', Vesting c' progId k { B with taken := taken } authority v' ∧ B.taken.toNat ≤ taken.toNat ∧
      (taken = B.taken ∨ B.owner ∈ signers ∧ B.start.toNat ≤ c.unixTimestamp.toNat ∧ taken.toNat ≤ B.free c.unixTimestamp) ∧
      v.splAmount.toNat + B.taken.toNat ≤ v'.splAmount.toNat + taken.toNat := by
  by_cases changed : c' = c
  · exact ⟨B.taken, v, changed ▸ L, Nat.le_refl _, Or.inl rfl, Nat.le_refl _⟩
  by_cases here : (metas[0]'tx.some_).key = k
  · obtain ⟨_, _, taken, v', _, _, sig, late, sum, free, amt, _, _, L', _⟩ := takes_its_share tx.bounds tx.once tx.exec changed tx.live L
      (by rw [List.getElem?_eq_getElem tx.some_]; exact congrArg some here)
    exact ⟨taken, v', L', by omega, Or.inr ⟨sig, late, free⟩, by omega⟩
  · obtain ⟨v', L', le⟩ := same_elsewhere tx.bounds tx.once tx.exec changed tx.live L tx.some_ tx.derived here
    exact ⟨B.taken, v', L', Nat.le_refl _, Or.inl rfl, Nat.add_le_add_right le _⟩

/-- What everybody else can do to a vesting account without this program: nothing, or send coins to its vault. On the
network this holds because only the program that owns an account can change its data, and because only this program can
sign for the vault's authority. It is a hypothesis here. -/
structure Outside (c c' : Chain) (k vault : Pubkey) : Prop where
  book : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  coins : ∀ v, c.accts vault = some v → ∃ v', c'.accts vault = some v' ∧ v'.data.size = v.data.size ∧
    byteArrayReadPubkey v'.data 32 = byteArrayReadPubkey v.data 32 ∧ byteArrayReadU32 v'.data 72 = byteArrayReadU32 v.data 72 ∧
    byteArrayReadU32 v'.data 109 = byteArrayReadU32 v.data 109 ∧ v.splAmount.toNat ≤ v'.splAmount.toNat

/-- Every history that begins at the chain `c₀` and in which the network's clock shows `now` or less whenever this program
runs. Nothing else is asked of the clock: it may stand still or go back. -/
inductive Until (c₀ : Chain) (progId k vault authority : Pubkey) (now : UInt64) : Chain → Prop where
  | start : Until c₀ progId k vault authority now c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (before : Until c₀ progId k vault authority now c)
      (clock : c.unixTimestamp ≤ now) (tx : Accepted c c' progId k authority metas signers ix) : Until c₀ progId k vault authority now c'
  | outside {c c' : Chain} (before : Until c₀ progId k vault authority now c) (o : Outside c c' k vault) :
      Until c₀ progId k vault authority now c'

/-- The whole program, every history. However many transactions there were, in whatever order and from whomever: up to
`now` the owner has taken out at most what the rule gives at `now`, and all the rest is in the vault. -/
theorem always_the_rest {c₀ c : Chain} {progId k authority : Pubkey} {B : Book} {v : ChainAcct} {now : UInt64}
    (L : Vesting c₀ progId k B authority v) (fair : B.taken.toNat ≤ B.free now) (h : Until c₀ progId k B.vault authority now c) :
    ∃ taken v', Vesting c progId k { B with taken := taken } authority v' ∧
      taken.toNat ≤ B.free now ∧ B.total.toNat ≤ v'.splAmount.toNat + B.free now := by
  suffices S : ∃ taken v', Vesting c progId k { B with taken := taken } authority v' ∧ taken.toNat ≤ B.free now by
    obtain ⟨taken, v', L', le⟩ := S
    exact ⟨taken, v', L', le, Nat.le_trans L'.backed (Nat.add_le_add_left le _)⟩
  induction h with
  | start => exact ⟨B.taken, v, L, fair⟩
  | next _ clock tx ih =>
    obtain ⟨t, w, L1, le⟩ := ih
    obtain ⟨t', w', L2, _, how, _⟩ := never_too_much tx L1
    refine ⟨t', w', L2, ?_⟩
    rcases how with h | ⟨_, _, h⟩
    · rw [h]; exact le
    · exact Nat.le_trans h (Rules.more_with_time (UInt64.le_iff_toNat_le.mp clock))
  | outside _ o ih =>
    obtain ⟨t, w, L1, le⟩ := ih
    obtain ⟨A, hA, oA, zA, rest⟩ := L1.book
    obtain ⟨A', hA', oA', dA'⟩ := o.book A hA
    obtain ⟨w', hw', zw', k1, k2, k3, w2⟩ := o.coins w L1.coins.1
    exact ⟨t, w', ⟨⟨A', hA', oA'.trans oA, by rw [dA']; exact ⟨zA, rest⟩⟩, ⟨hw', zw'.trans L1.coins.2⟩,
      ⟨k1.trans L1.owned.1, k2.trans L1.owned.2.1, k3.trans L1.owned.2.2⟩, Nat.le_trans L1.backed (Nat.add_le_add_right w2 _)⟩, le⟩

end Vest
