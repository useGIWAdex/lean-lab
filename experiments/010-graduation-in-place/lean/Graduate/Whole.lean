/- The whole program: every instruction together, and every history of a curve. -/
import Graduate.Whole.Claim
import Graduate.Whole.Sell
import Graduate.Whole.Buy
import Graduate.Whole.Graduate
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Graduate.Whole
open Graduate.Program Graduate.Rules

/-- The program refuses everything except its six instructions: a transaction that changed something has
instruction data, and its first byte is 0, 1, 2, 3, 4 or 5. -/
theorem known_instruction
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c) :
    1 ≤ ix.size ∧ (byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5) := by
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
  have n4 : (byteArrayRead ix 0 == 4) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have n5 : (byteArrayRead ix 0 == 5) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  simp only [n0, n1, n2, n3, n4, n5, Bool.false_eq_true, ↓reduceIte] at hBranch
  cases hBranch

/-- A transaction to the program at `progId` that turns the chain `c` into a different chain `c'` and whose curve
is the account `k`: the curve is listed first when fees are claimed or the coin graduates, and second in the other instructions. -/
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
  curve : (metas[if byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 then 0 else 1]?).map TxAccMeta.key = some k

/-- The whole program, one transaction. If the curve at `k` shows a good state and the network accepts any transaction
to the program for this curve, then the curve shows a good state again, and the change is one step of the rules.
The deposit is the same. (`coin` is what the token program keeps true of the coin; see `CoinFacts`.) -/
theorem whole
    {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (tx : Accepted c c' progId k metas signers ix) (coin : Coin c k)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId k rent s) :
    ∃ op t, step s op = some t ∧ Good t ∧ Shows c' progId k rent t := by
  obtain ⟨room, h | h | h | h | h | h⟩ := known_instruction tx.bounds tx.once tx.exec tx.changed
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
  · have hk := tx.curve
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, st, sh', _⟩ := graduate_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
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
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId k rent s) :
    ∃ t, Good t ∧ t.pool = s.pool ∧ t.vSol = s.vSol ∧ t.vTok = s.vTok ∧ Shows c' progId k rent t := by
  have stg := sh.stage
  obtain ⟨a, ha, oa, za, b0, vS, vT, cF, pF, la, v, hv, zv, av⟩ := sh.curve
  obtain ⟨a', ha', oa', da', la', rest⟩ := o.both a ha
  obtain ⟨v', hv', zv', more, max⟩ := rest v hv zv
  refine ⟨{ s with sol := s.sol + (a'.lamports.toNat - a.lamports.toNat), vault := v'.splAmount.toNat }, ?_, rfl, rfl, rfl, sh.rentPos, ?_, a', ha', oa'.trans oa, ?_⟩
  · have := g.covered
    have := g.coins
    exact ⟨g.solPos, g.tokPos, g.vSolLow, g.vTokLow, g.curve, by dsimp only; omega, by dsimp only; omega, max⟩
  · intro x hx
    rw [ha'] at hx; cases hx
    rw [da']; exact stg a ha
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
    obtain ⟨t, g', _, _, _, sh'⟩ := outside_step o g sh
    exact ⟨t, g', sh'⟩

/-! ## After graduation -/

/-- What happens to a coin from the chain `c₀` on: accepted transactions to the program for this coin and whatever
everybody else does, in any order and number. -/
inductive Later (progId k : Pubkey) (c₀ : Chain) : Chain → Prop where
  | now : Later progId k c₀ c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : Later progId k c₀ c) (coin : Coin c k) (tx : Accepted c c' progId k metas signers ix) : Later progId k c₀ c'
  | outside {c c' : Chain} (before : Later progId k c₀ c) (o : Outside c c' k) : Later progId k c₀ c'

theorem later_pool {progId k : Pubkey} {c₀ c : Chain} {rent : Nat} {s : State} (g : Good s) (p : s.pool = true)
    (sh : Shows c₀ progId k rent s) (h : Later progId k c₀ c) :
    ∃ t, Good t ∧ t.pool = true ∧ s.vSol * s.vTok ≤ t.vSol * t.vTok ∧ Shows c progId k rent t := by
  induction h with
  | now => exact ⟨s, g, p, Nat.le_refl _, sh⟩
  | next _ coin tx ih =>
    obtain ⟨t, gt, pt, le, sht⟩ := ih
    obtain ⟨op, u, st, gu, shu⟩ := whole tx coin gt sht
    exact ⟨u, gu, stays_graduated (.next op .none st) pt, Nat.le_trans le (product_step pt st), shu⟩
  | outside _ o ih =>
    obtain ⟨t, gt, pt, le, sht⟩ := ih
    obtain ⟨u, gu, pu, e1, e2, shu⟩ := outside_step o gt sht
    exact ⟨u, gu, pu.trans pt, by rw [e1, e2]; exact le, shu⟩

/-- **Once, on the chain.** After an accepted graduation, and whatever follows, a second one changes nothing: there is no
accepted instruction 5 for this coin again. -/
theorem once_on_chain {progId k : Pubkey} {c₀ c₁ c c' : Chain} {rent : Nat} {m m' : List TxAccMeta} {sg sg' : List Pubkey} {ix ix' : ByteArray}
    (h : History progId k c₀ rent) (tx : Accepted c₀ c₁ progId k m sg ix) (op : byteArrayRead ix 0 = 5)
    (after : Later progId k c₁ c) (again : Accepted c c' progId k m' sg' ix') : byteArrayRead ix' 0 ≠ 5 := by
  intro op'
  obtain ⟨s, g, sh⟩ := whole_history h
  have hk := tx.curve
  rw [ite_eq_left (by rw [op]; decide)] at hk
  obtain ⟨t, st, sh', _⟩ := graduate_whole tx.bounds tx.once (known_instruction tx.bounds tx.once tx.exec tx.changed).1 op
    tx.exec tx.changed tx.live g hk sh
  have pt : t.pool = true := by rw [(graduate_eq st).2]
  obtain ⟨u, gu, pu, _, shu⟩ := later_pool (good_step g st) pt sh' after
  have hk' := again.curve
  rw [ite_eq_left (by rw [op']; decide)] at hk'
  obtain ⟨w, sw, _⟩ := graduate_whole again.bounds again.once (known_instruction again.bounds again.once again.exec again.changed).1 op'
    again.exec again.changed again.live gu hk' shu
  have := (graduate_eq sw).1.1
  rw [pu] at this; cases this

/-- **The floor, on the chain.** At the moment when a coin graduates, its account holds `n` real lamports of the formula and
`t` real coins. At any later moment it holds more than its deposit by at least the share `t / SUPPLY` of `n`. No
transaction by anybody can break that. (`n` and `t` are the two numbers in the account, at 104 and 112.) -/
theorem floor_on_chain {progId k : Pubkey} {c₀ c₁ c : Chain} {rent : Nat} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h : History progId k c₀ rent) (tx : Accepted c₀ c₁ progId k m sg ix) (op : byteArrayRead ix 0 = 5) (after : Later progId k c₁ c) :
    ∃ a, c.accts k = some a ∧
      (byteArrayReadU64 (c₁.acctOrEmpty k).data 104).toNat * (byteArrayReadU64 (c₁.acctOrEmpty k).data 112).toNat ≤ (a.lamports.toNat - rent) * SUPPLY := by
  obtain ⟨s, g, sh⟩ := whole_history h
  have hk := tx.curve
  rw [ite_eq_left (by rw [op]; decide)] at hk
  obtain ⟨t, st, sh', _⟩ := graduate_whole tx.bounds tx.once (known_instruction tx.bounds tx.once tx.exec tx.changed).1 op
    tx.exec tx.changed tx.live g hk sh
  have pt : t.pool = true := by rw [(graduate_eq st).2]
  obtain ⟨u, gu, pu, le, shu⟩ := later_pool (good_step g st) pt sh' after
  obtain ⟨A, hA, _, _, _, vS, vT, _⟩ := sh'.curve
  obtain ⟨a, ha, _, _, _, _, _, _, _, la, _⟩ := shu.curve
  have cov := gu.covered; have co := gu.coins; have mx := gu.vaultMax
  rw [pu] at cov co; simp only [gapSol, gapTok] at cov co
  rw [acctOrEmpty_eq hA, vS, vT]
  exact ⟨a, ha, Nat.le_trans le (Nat.mul_le_mul (by omega) (by omega))⟩

#print axioms whole
#print axioms whole_history
end Graduate.Whole
