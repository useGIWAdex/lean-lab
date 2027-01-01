/- The whole program: every instruction together, and every history of a pool. -/
import Pool.Whole.Claim
import Pool.Whole.Sell
import Pool.Whole.Buy
import Pool.Whole.Open
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Pool.Whole
open Pool.Program Pool.Rules

/-- The program refuses everything except its five instructions: a transaction that changed something has
instruction data, and its first byte is 0, 1, 2, 3 or 4. -/
theorem known_instruction
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c) :
    1 ≤ ix.size ∧ (byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  svm_peel_prefix run with b
  have room : 1 ≤ ix.size := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    have : (1 : UInt64).toNat ≤ (UInt64.ofNat ix.size).toNat := UInt64.le_iff_toNat_le.mp h_guard
    rw [hh]; exact this
  refine ⟨room, ?_⟩
  have hOp := byte0 bounds b room rfl
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  rw [hOp] at hBranch
  refine Classical.byContradiction fun no => ?_
  have n0 : (byteArrayRead ix 0 == 0) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inl h)
  have n1 : (byteArrayRead ix 0 == 1) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inl h))
  have n2 : (byteArrayRead ix 0 == 2) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inl h)))
  have n3 : (byteArrayRead ix 0 == 3) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have n4 : (byteArrayRead ix 0 == 4) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inr h))))
  simp only [n0, n1, n2, n3, n4, Bool.false_eq_true, ↓reduceIte] at hBranch
  cases hBranch

/-- A transaction to the program at `progId` that turns the chain `c` into a different chain `c'` and whose pool
is the account `k`: the pool is listed first when fees are claimed, and second in the other instructions. -/
structure Accepted (c c' : Chain) (progId k : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  /-- it fits the network's limits -/
  bounds : AgaveTxBounds c metas signers ix
  /-- no account is listed twice -/
  once : (metas.map TxAccMeta.key).Nodup
  /-- the accounts it may write hold some lamports, as every account on the network does -/
  live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0
  /-- the network runs the program, with the framework's models of the token program and the system program -/
  exec : executeChainTxn c progId entrypoint metas signers ix = c'
  changed : c' ≠ c
  pool : (metas[if byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 then 0 else 1]?).map TxAccMeta.key = some k

/-- The whole program, one transaction. If the pool at `k` shows a good state and the network accepts any transaction
to the program for this pool, then the pool shows a good state again, and the change is one step of the rules.
The deposit is the same. (`coin` is what the token program keeps true of the coin; see `CoinFacts`.) -/
theorem whole
    {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (tx : Accepted c c' progId k metas signers ix) (coin : Coin c k)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId k rent s) :
    ∃ op t, step s op = some t ∧ Good t ∧ Shows c' progId k rent t := by
  obtain ⟨room, h | h | h | h | h⟩ := known_instruction tx.bounds tx.once tx.exec tx.changed
  · have hk := tx.pool
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨A, hA, _, _, b0, _⟩ := sh.pool
    have := (open_whole tx.bounds tx.once room h tx.exec tx.changed tx.live hk).1
    rw [acctOrEmpty_eq hA, b0] at this
    exact absurd this (by decide)
  · have hk := tx.pool
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, _, st, sh', _⟩ := buy_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    exact ⟨_, t, st, good_step g st, sh'⟩
  · have hk := tx.pool
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, _, st, sh', _⟩ := sell_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    exact ⟨_, t, st, good_step g st, sh'⟩
  · have hk := tx.pool
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _⟩ := claimCreator_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    exact ⟨_, t, st, good_step g st, sh'⟩
  · have hk := tx.pool
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _⟩ := claimPad_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    exact ⟨_, t, st, good_step g st, sh'⟩

/-- What everybody else can do to a pool without this program: nothing, or send it SOL, or send coins to its vault.
On the network this holds because only the program that owns an account can take its lamports or change its data, and
because only this program can sign for the vault. It is a hypothesis here. -/
structure Outside (c c' : Chain) (k : Pubkey) : Prop where
  both : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a.lamports.toNat ≤ a'.lamports.toNat ∧
    ∀ v, c.accts (byteArrayReadPubkey a.data 40) = some v → v.data.size = 165 →
      ∃ v', c'.accts (byteArrayReadPubkey a.data 40) = some v' ∧ v'.data.size = 165 ∧
        v.splAmount.toNat ≤ v'.splAmount.toNat ∧ v'.splAmount.toNat ≤ SUPPLY

theorem outside_step {c c' : Chain} {progId k : Pubkey} (o : Outside c c' k)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId k rent s) : ∃ t, Good t ∧ t.rSol * t.rTok = s.rSol * s.rTok ∧ Shows c' progId k rent t := by
  obtain ⟨a, ha, oa, za, b0, vS, vT, cF, pF, la, v, hv, zv, av⟩ := sh.pool
  obtain ⟨a', ha', oa', da', la', rest⟩ := o.both a ha
  obtain ⟨v', hv', zv', more, max⟩ := rest v hv zv
  refine ⟨{ s with sol := s.sol + (a'.lamports.toNat - a.lamports.toNat), vault := v'.splAmount.toNat }, ?_, rfl, sh.rentPos, a', ha', oa'.trans oa, ?_⟩
  · have := g.covered
    have := g.coins
    exact ⟨g.solPos, g.tokPos, by dsimp only; omega, by dsimp only; omega, max⟩
  · rw [da']
    exact ⟨za, b0, vS, vT, cF, pF, by dsimp only; omega, v', hv', zv', rfl⟩

/-- Every history of a pool: it begins with an accepted `open`; after that come, in any order and number, accepted
transactions to the program for this pool and whatever everybody else does. `rent` is the deposit, and `l` and `n` are
the lamports and the coins that the pool opened with. -/
inductive History (progId k : Pubkey) (l n rent : Nat) : Chain → Prop where
  | opens {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (tx : Accepted c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 0)
      (sol : l = (byteArrayReadU64 ix 2).toNat) (deposit : rent + l = (c.acctOrEmpty k).lamports.toNat)
      (coins : ∃ v, c'.accts (byteArrayReadPubkey (c'.acctOrEmpty k).data 40) = some v ∧ n = v.splAmount.toNat) :
      History progId k l n rent c'
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : History progId k l n rent c) (coin : Coin c k) (tx : Accepted c c' progId k metas signers ix) : History progId k l n rent c'
  | outside {c c' : Chain} (before : History progId k l n rent c) (o : Outside c c' k) : History progId k l n rent c'

/-- The whole program, every history. At any moment after it opened, the pool shows a good state: in particular its
account holds, above the deposit, all SOL of the formula and every fee that waits, and its vault holds the coins of the
formula. And the liquidity is still there: `rSol * rTok` is not less than at the start. -/
theorem whole_history {progId k : Pubkey} {l n rent : Nat} {c : Chain} (h : History progId k l n rent c) :
    ∃ s, Good s ∧ l * n ≤ s.rSol * s.rTok ∧ Shows c progId k rent s := by
  induction h with
  | opens tx op sol deposit coins =>
    have hk := tx.pool
    rw [ite_eq_right (by rw [op]; decide)] at hk
    have room := (known_instruction tx.bounds tx.once tx.exec tx.changed).1
    obtain ⟨_, _, ⟨_, _, vault, _, v, st, sh, _, _, _, _, at40, _, _, _, _, _, _, hv, _⟩, _⟩ :=
      open_whole tx.bounds tx.once room op tx.exec tx.changed tx.live hk
    obtain ⟨v', hv', hn⟩ := coins
    rw [at40, hv] at hv'
    obtain rfl := Option.some.inj hv'
    subst sol; subst hn
    have e : rent = (_ : Nat) - (byteArrayReadU64 _ 2).toNat := Nat.eq_sub_of_add_eq deposit
    exact ⟨_, good_opened st, Nat.le_refl _, e ▸ sh⟩
  | next _ coin tx ih =>
    obtain ⟨s, g, p, sh⟩ := ih
    obtain ⟨_, t, st, g', sh'⟩ := whole tx coin g sh
    exact ⟨t, g', Nat.le_trans p (product_step st), sh'⟩
  | outside _ o ih =>
    obtain ⟨s, g, p, sh⟩ := ih
    obtain ⟨t, g', same, sh'⟩ := outside_step o g sh
    exact ⟨t, g', same ▸ p, sh'⟩

/-- The liquidity stays, on the chain: at any moment after a pool opened with `l` lamports and `n` coins, its account
holds more than its deposit by at least the share `n / SUPPLY` of `l`. No transaction by anybody can break that. -/
theorem floor_on_chain {progId k : Pubkey} {l n rent : Nat} {c : Chain} (h : History progId k l n rent c) :
    ∃ a, c.accts k = some a ∧ l * n ≤ (a.lamports.toNat - rent) * SUPPLY := by
  obtain ⟨s, g, p, sh⟩ := whole_history h
  obtain ⟨a, ha, _, _, _, _, _, _, _, la, _⟩ := sh.pool
  refine ⟨a, ha, Nat.le_trans p (Nat.mul_le_mul ?_ (Nat.le_trans g.coins g.vaultMax))⟩
  have := g.covered; omega

end Pool.Whole
