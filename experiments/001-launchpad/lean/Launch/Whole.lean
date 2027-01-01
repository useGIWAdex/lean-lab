/- The whole program: every instruction together, and every history of a curve. -/
import Launch.Whole.Claim
import Launch.Whole.Sell
import Launch.Whole.Buy
import Launch.Whole.Launch
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Launch.Whole
open Launch.Program Launch.Rules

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

/-- A transaction to the program at `progId` that turns the chain `c` into a different chain `c'` and whose curve
is the account `k`: the curve is listed first when fees are claimed, and second in the other instructions. -/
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
  curve : (metas[if byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 then 0 else 1]?).map TxAccMeta.key = some k

/-- The whole program, one transaction. If the curve at `k` shows a good state and the network accepts any transaction
to the program for this curve, then the curve shows a good state again, and the change is one step of the rules.
The deposit is the same. (`coin` is what the token program keeps true of the coin; see `CoinFacts`.) -/
theorem whole
    {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (tx : Accepted c c' progId k metas signers ix) (coin : Coin c k)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId k rent s) :
    ∃ op t, step s op = some t ∧ Good t ∧ Shows c' progId k rent t := by
  obtain ⟨room, h | h | h | h | h⟩ := known_instruction tx.bounds tx.once tx.exec tx.changed
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨A, hA, _, _, b0, _⟩ := sh.curve
    have := (launch_whole tx.bounds tx.once room h tx.exec tx.changed tx.live hk).1
    rw [acctOrEmpty_eq hA, b0] at this
    exact absurd this (by decide)
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, _, st, sh', _⟩ := buy_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    exact ⟨_, t, st, good_step g st, sh'⟩
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, _, st, sh', _⟩ := sell_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    exact ⟨_, t, st, good_step g st, sh'⟩
  · have hk := tx.curve
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _⟩ := claimCreator_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    exact ⟨_, t, st, good_step g st, sh'⟩
  · have hk := tx.curve
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _⟩ := claimPad_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    exact ⟨_, t, st, good_step g st, sh'⟩

/-- What everybody else can do to a curve without this program: nothing, or send it SOL, or send coins to its vault.
On the network this holds because only the program that owns an account can take its lamports or change its data, and
because only this program can sign for the vault. It is a hypothesis here. -/
structure Outside (c c' : Chain) (k : Pubkey) : Prop where
  both : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a.lamports.toNat ≤ a'.lamports.toNat ∧
    ∀ v, c.accts (byteArrayReadPubkey a.data 40) = some v → v.data.size = 165 →
      ∃ v', c'.accts (byteArrayReadPubkey a.data 40) = some v' ∧ v'.data.size = 165 ∧
        v.splAmount.toNat ≤ v'.splAmount.toNat ∧ v'.splAmount.toNat ≤ SUPPLY

theorem outside_step {c c' : Chain} {progId k : Pubkey} (o : Outside c c' k)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId k rent s) : ∃ t, Good t ∧ Shows c' progId k rent t := by
  obtain ⟨a, ha, oa, za, b0, vS, vT, cF, pF, la, v, hv, zv, av⟩ := sh.curve
  obtain ⟨a', ha', oa', da', la', rest⟩ := o.both a ha
  obtain ⟨v', hv', zv', more, max⟩ := rest v hv zv
  refine ⟨{ s with sol := s.sol + (a'.lamports.toNat - a.lamports.toNat), vault := v'.splAmount.toNat }, ?_, sh.rentPos, a', ha', oa'.trans oa, ?_⟩
  · have := g.covered
    have := g.coins
    exact ⟨g.vSolLow, g.vTokHigh, g.vTokLow, g.curve, by dsimp only; omega, by dsimp only; omega, max⟩
  · rw [da']
    exact ⟨za, b0, vS, vT, cF, pF, by dsimp only; omega, v', hv', zv', rfl⟩

/-- Every history of a curve: it begins with an accepted launch; after that come, in any order and number, accepted
transactions to the program for this curve and whatever everybody else does. `rent` is the deposit at the launch. -/
inductive History (progId k : Pubkey) : Chain → Nat → Prop where
  | launch {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (tx : Accepted c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 0) :
      History progId k c' (c.acctOrEmpty k).lamports.toNat
  | next {c c' : Chain} {rent : Nat} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : History progId k c rent) (coin : Coin c k) (tx : Accepted c c' progId k metas signers ix) : History progId k c' rent
  | outside {c c' : Chain} {rent : Nat} (before : History progId k c rent) (o : Outside c c' k) : History progId k c' rent

/-- The whole program, every history. At any moment after its launch the curve shows a good state: in particular its
account holds, above the deposit, all SOL that the formula owes for the coins sold, and every fee that waits. -/
theorem whole_history {progId k : Pubkey} {c : Chain} {rent : Nat} (h : History progId k c rent) :
    ∃ s, Good s ∧ Shows c progId k rent s := by
  induction h with
  | launch tx op =>
    have hk := tx.curve
    rw [ite_eq_right (by rw [op]; decide)] at hk
    have room := (known_instruction tx.bounds tx.once tx.exec tx.changed).1
    exact ⟨start, good_start, (launch_whole tx.bounds tx.once room op tx.exec tx.changed tx.live hk).2.1⟩
  | next _ coin tx ih =>
    obtain ⟨s, g, sh⟩ := ih
    obtain ⟨_, t, _, g', sh'⟩ := whole tx coin g sh
    exact ⟨t, g', sh'⟩
  | outside _ o ih =>
    obtain ⟨s, g, sh⟩ := ih
    exact outside_step o g sh

#print axioms whole
#print axioms whole_history
end Launch.Whole
