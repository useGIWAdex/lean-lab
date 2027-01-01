/- The whole program: whatever the network accepts before the date, the lock stays and its coins stay. -/
import Lock.Draw
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock
open Lock.Program
set_option maxHeartbeats 2000000

/-- What we assume about the vault's authority, an address derived from the lock `k` with SHA-256. `first` is the
lock that the transaction is about. -/
structure Derived (progId k authority first : Pubkey) (signers : List Pubkey) : Prop where
  /-- nobody signs for it with a key -/
  noKey : authority ∉ signers
  /-- this transaction does not bring another lock whose derived address is the same -/
  noTwin : ∀ bump, pdaDerive (pda3SeedsBytes tag first bump) (pubkeyToBytes progId) = pubkeyToBytes authority → first = k

/-- An accepted instruction about another lock, or about a new one: this lock is the same, and its vault has no
fewer coins. -/
theorem stays_locked_elsewhere
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k vault authority : Pubkey} {date : UInt64} {v : ChainAcct} (L : Locked c progId k date vault authority v)
    (L0 : 0 < metas.length) (D : Derived progId k authority (metas[0]'L0).key signers) (other : (metas[0]'L0).key ≠ k) :
    ∃ v', Locked c' progId k date vault authority v' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat := by
  obtain ⟨A, hA, oA, zA, rest⟩ := L.lock
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  have nd : ∀ j, b.nonDup j = true := fun _ => rfl
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  subst com
  have vz := L.coins.2
  -- an account of 112 bytes in place 0 is not the vault
  have far : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112 → vault ≠ (metas[0]'L0).key := by
    intro h e
    have S := slot_at b nd L0
    have cv := L.coins.1
    rw [e] at cv
    have at0 : b.acct ⟨0, L0⟩ = v := acctOrEmpty_eq cv
    rw [S.len, at0, vz] at h
    exact absurd h (by decide)
  have easy : (b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112 ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 200) →
        post.mem x = b.sPre.mem x) →
      ∃ v', Locked (commitTx c metas signers post) progId k date vault authority v' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat := by
    rintro ⟨z, mem⟩
    exact ⟨v, ⟨⟨A, others_same bounds b nd L0 mem live other.symm hA, oA, zA, rest⟩,
      ⟨others_same bounds b nd L0 mem live (far z) L.coins.1, vz⟩, L.owned⟩, Nat.le_refl _⟩
  svm_peel_prefix run with b
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 4) (body := create) hBranch
    svm_peel_prefix hBranch with b
    exact easy (create_writes b L0 nd hBranch)
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 7) (body := fun a0 pid _ _ => withdraw a0 pid) hBranch
    svm_peel_prefix hBranch with b
    have L7 : 7 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
    obtain ⟨z0, z3, z4, ⟨amt, sum⟩, lam, wr, who, der, mem⟩ := withdraw_facts bounds b L7 nd hBranch
    have sz : ∀ (i : Nat) (h : i < metas.length) (n : UInt64), b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) = n →
        (b.acct ⟨i, h⟩).data.size = n.toNat := fun i h n e => by
      have S := slot_at b nd h
      have := S.hi
      rw [S.len] at e
      have := congrArg UInt64.toNat e
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    have s3 := sz 3 (by omega) _ z3
    have s4 := sz 4 (by omega) _ z4
    have atk : ∀ (i : Nat) (h : i < metas.length) (κ : Pubkey) (B : ChainAcct), c.accts κ = some B → (metas[i]'h).key = κ → b.acct ⟨i, h⟩ = B :=
      fun i h κ B hB e => by subst e; exact acctOrEmpty_eq hB
    have apart : ∀ (i j : Nat) (hi : i < metas.length) (hj : j < metas.length), j ≠ i → ∀ x : UInt64, (b.slotPtr j).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr j).toNat + 88 + (b.acct ⟨j, hj⟩).data.size →
        ¬ ((b.slotPtr i).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size) := by
      intro i j hi hj ne x x1 x2
      rcases Nat.lt_or_gt_of_ne ne with h | h
      · have := slot_order bounds b nd h hi; omega
      · have := slot_order bounds b nd h hj; omega
    have e165 : (165 : UInt64).toNat = 165 := rfl
    -- an account in another place than 3 and 4 is the same
    have elsewhere : ∀ (κ : Pubkey) (B : ChainAcct), c.accts κ = some B → κ ≠ (metas[3]'(by omega)).key → κ ≠ (metas[4]'(by omega)).key →
        (commitTx c metas signers post).accts κ = some B := by
      intro κ B hB n3 n4
      refine same_back bounds b nd hB live fun j hj e x x1 x2 => ?_
      have at_ := atk j hj κ B hB e
      have j3 : j ≠ 3 := by rintro rfl; exact n3 e.symm
      have j4 : j ≠ 4 := by rintro rfl; exact n4 e.symm
      have a3 := apart 3 j (by omega) hj j3 x (by omega) (by rw [at_]; omega)
      have a4 := apart 4 j (by omega) hj j4 x (by omega) (by rw [at_]; omega)
      have := (slot_at b nd hj).lo
      exact mem x (by omega) (by omega) (by omega) (by omega)
    -- the lock itself is not one of the two token accounts
    have n3 : k ≠ (metas[3]'(by omega)).key := fun e => by
      rw [atk 3 (by omega) k A hA e.symm, zA] at s3; exact absurd s3 (by decide)
    have n4 : k ≠ (metas[4]'(by omega)).key := fun e => by
      rw [atk 4 (by omega) k A hA e.symm, zA] at s4; exact absurd s4 (by decide)
    have lock' := elsewhere k A hA n3 n4
    -- the coins do not leave our vault: only this lock's address may move them
    have v3 : vault ≠ (metas[3]'(by omega)).key := fun e => by
      have S := slot_at b nd (i := 3) (by omega)
      rw [atk 3 (by omega) vault v L.coins.1 e.symm] at S
      have own := S.address (o := 32) (by omega)
      have del := S.word32 (o := 72) (by omega)
      rw [L.owned.1] at own
      rw [L.owned.2] at del
      have a5 : (metas[5]'(by omega)).key = authority := by
        rcases who with h | h
        · exact h.symm.trans own
        · exact absurd (del.symm.trans h) (by decide)
      rw [a5] at der
      obtain ⟨bump, h⟩ := der D.noKey
      exact other (D.noTwin bump h)
    by_cases v4 : vault = (metas[4]'(by omega)).key
    · -- somebody withdrew into our vault
      have cv := L.coins.1
      rw [v4] at cv
      have S := slot_at b nd (i := 4) (by omega)
      have at4 := atk 4 (by omega) vault v L.coins.1 v4.symm
      rw [at4] at S
      have S4 := S.hi
      have lo4 := S.lo
      have dp := S.dp
      have keep : ∀ x : UInt64, (b.slotPtr 4).toNat ≤ x.toNat → x.toNat < (b.slotPtr 4).toNat + 253 →
          ¬ ((b.slotPtr 4).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 80) →
          ¬ ((b.slotPtr 4).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 160) → post.mem x = b.sPre.mem x := fun x x1 x2 y1 y2 => by
        have a3 := apart 3 4 (by omega) (by omega) (by decide) x x1 (by rw [at4]; omega)
        exact mem x (by omega) (by omega) y1 y2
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
      refine ⟨v', ⟨⟨A, lock', oA, zA, rest⟩, ⟨by rw [v4]; exact hv', by omega⟩, ?_, ?_⟩, ?_⟩
      · exact (pubkey_same fun i _ _ => byte i (by omega) (by omega)).trans L.owned.1
      · exact (u32_same fun i _ _ => byte i (by omega) (by omega)).trans L.owned.2
      · have w1 := words' 64 (by omega)
        have w0 := S.word (o := 64) (by omega)
        change v.splAmount.toNat ≤ (byteArrayReadU64 v'.data 64).toNat
        rw [w1]
        change b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64) = v.splAmount at w0
        rw [w0] at sum
        change v.splAmount.toNat ≤ (post.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64)).toNat
        omega
    · exact ⟨v, ⟨⟨A, lock', oA, zA, rest⟩, ⟨elsewhere vault v L.coins.1 v3 v4, vz⟩, L.owned⟩, Nat.le_refl _⟩
  split at hBranch
  · replace hBranch := wrapPrefix b (k := 2) (body := extend) hBranch
    svm_peel_prefix hBranch with b
    exact easy (extend_writes b L0 nd hBranch)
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

/-- Whatever the network accepts before the date, whoever signs it and whichever lock it is about: the lock is still
there, its date has not come closer, and its vault has no fewer coins. -/
theorem stays_locked
    {c c' : Chain} {progId k vault authority : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (tx : Accepted c c' progId k authority metas signers ix)
    {date : UInt64} {v : ChainAcct} (L : Locked c progId k date vault authority v) (early : c.unixTimestamp < date) :
    ∃ date' v', date ≤ date' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat ∧ Locked c' progId k date' vault authority v' := by
  by_cases changed : c' = c
  · exact ⟨date, v, UInt64.le_refl _, Nat.le_refl _, changed ▸ L⟩
  by_cases here : (metas[0]'tx.some_).key = k
  · obtain ⟨d, le, L'⟩ := stays_locked_here tx.bounds tx.once tx.exec tx.live L early (by rw [List.getElem?_eq_getElem tx.some_]; exact congrArg some here)
    exact ⟨d, v, le, Nat.le_refl _, L'⟩
  · obtain ⟨v', L', le⟩ := stays_locked_elsewhere tx.bounds tx.once tx.exec changed tx.live L tx.some_ tx.derived here
    exact ⟨date, v', UInt64.le_refl _, le, L'⟩

/-- What everybody else can do to a lock without this program: nothing, or send coins to its vault. On the network this
holds because only the program that owns an account can change its data, and because only this program can sign for the
vault's authority. It is a hypothesis here. -/
structure Outside (c c' : Chain) (k vault : Pubkey) : Prop where
  lock : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  coins : ∀ v, c.accts vault = some v → ∃ v', c'.accts vault = some v' ∧ v'.data.size = v.data.size ∧
    byteArrayReadPubkey v'.data 32 = byteArrayReadPubkey v.data 32 ∧ byteArrayReadU32 v'.data 72 = byteArrayReadU32 v.data 72 ∧
    v.splAmount.toNat ≤ v'.splAmount.toNat

/-- Every history that begins at the chain `c₀` and in which each transaction to the program runs before `date`. -/
inductive Before (c₀ : Chain) (progId k vault authority : Pubkey) (date : UInt64) : Chain → Prop where
  | start : Before c₀ progId k vault authority date c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (before : Before c₀ progId k vault authority date c)
      (early : c.unixTimestamp < date) (tx : Accepted c c' progId k authority metas signers ix) : Before c₀ progId k vault authority date c'
  | outside {c c' : Chain} (before : Before c₀ progId k vault authority date c) (o : Outside c c' k vault) :
      Before c₀ progId k vault authority date c'

/-- The whole program, every history: until the date comes, the vault never has fewer coins than at the start. -/
theorem never_early {c₀ c : Chain} {progId k vault authority : Pubkey} {date : UInt64} {v : ChainAcct}
    (L : Locked c₀ progId k date vault authority v) (h : Before c₀ progId k vault authority date c) :
    ∃ date' v', date ≤ date' ∧ v.splAmount.toNat ≤ v'.splAmount.toNat ∧ Locked c progId k date' vault authority v' := by
  induction h with
  | start => exact ⟨date, v, UInt64.le_refl _, Nat.le_refl _, L⟩
  | next _ early tx ih =>
    obtain ⟨d, w, d1, w1, L1⟩ := ih
    obtain ⟨d', w', d2, w2, L2⟩ := stays_locked tx L1 (UInt64.lt_of_lt_of_le early d1)
    exact ⟨d', w', UInt64.le_trans d1 d2, Nat.le_trans w1 w2, L2⟩
  | outside _ o ih =>
    obtain ⟨d, w, d1, w1, L1⟩ := ih
    obtain ⟨A, hA, oA, zA, b0, vA, dA⟩ := L1.lock
    obtain ⟨A', hA', oA', dA'⟩ := o.lock A hA
    obtain ⟨w', hw', zw', k1, k2, w2⟩ := o.coins w L1.coins.1
    exact ⟨d, w', d1, Nat.le_trans w1 w2, ⟨A', hA', oA'.trans oA, by rw [dA']; exact ⟨zA, b0, vA, dA⟩⟩,
      ⟨hw', zw'.trans L1.coins.2⟩, k1.trans L1.owned.1, k2.trans L1.owned.2⟩

#print axioms stays_locked
#print axioms never_early
end Lock
