/- The whole program: every instruction together, and every history of a curve. -/
import Promises.Whole.Claim
import Promises.Whole.Sell
import Promises.Whole.Buy
import Promises.Whole.Graduate
import Promises.Whole.Start
import Promises.Whole.Held
import Promises.Whole.Release
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Promises.Whole
open Promises.Program Promises.Rules

/-- The program refuses everything except its eight instructions: a transaction that changed something has
instruction data, and its first byte is one of 0 to 7. -/
theorem known_instruction
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c) :
    1 ≤ ix.size ∧ (byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨ byteArrayRead ix 0 = 7) := by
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
  have n5 : (byteArrayRead ix 0 == 5) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have n6 : (byteArrayRead ix 0 == 6) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have n7 : (byteArrayRead ix 0 == 7) = false := beq_eq_false_iff_ne.mpr fun h => no (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))
  simp only [n0, n1, n2, n3, n4, n5, n6, n7, Bool.false_eq_true, ↓reduceIte] at hBranch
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

/-- What an instruction asks for, in the words of the rules. `now` is the network's clock. -/
def asks (now : Nat) (ix : ByteArray) : Op :=
  let n := (byteArrayReadU64 ix 1).toNat
  let op := byteArrayRead ix 0
  if op = 1 then .buy n else if op = 2 then .sell n else if op = 3 then .claimCreator else if op = 4 then .claimPad
  else if op = 5 then .graduate else if op = 6 then .buyHeld now n else .release now n

theorem seen_le (t : UInt64) : seen t ≤ t.toNat := by unfold seen; split <;> omega

/-- **The whole program, one transaction.** If the account at `k` shows a good state and the network accepts any transaction
to the program for this coin, then the account shows a good state again, and the change is exactly what the rules do with
the instruction, at the time of the network's clock. The deposit is the same. (`coin` is what the token program keeps true
of the coin; see `CoinFacts`.) -/
theorem whole
    {c c' : Chain} {progId k : Pubkey} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (tx : Accepted c c' progId k metas signers ix) (coin : Coin c k)
    {rent : Nat} {s : State} {m : Mark} (g : Good s) (sh : Shows c progId k rent s) (n : Notes c k m) :
    ∃ q, pstep ⟨s, m⟩ (seen c.unixTimestamp) (asks c.unixTimestamp.toNat ix) = some q ∧ Good q.s ∧ Shows c' progId k rent q.s ∧ Notes c' k q.m := by
  obtain ⟨room, h | h | h | h | h | h | h | h⟩ := known_instruction tx.bounds tx.once tx.exec tx.changed
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨A, hA, _, _, b0, _⟩ := sh.curve
    have := (launch_whole tx.bounds tx.once room h tx.exec tx.changed tx.live hk).1
    rw [acctOrEmpty_eq hA, b0] at this
    exact absurd this (by decide)
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, _, st, sh', _, _, _, _, _, _, nn⟩ := buy_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    refine ⟨⟨t, _⟩, ?_, good_step g st, sh', nn m n⟩
    rw [show asks c.unixTimestamp.toNat ix = .buy (byteArrayReadU64 ix 1).toNat by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => by cases x.1), st]; rfl
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, _, st, sh', _, _, _, _, _, _, nn⟩ := sell_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    refine ⟨⟨t, _⟩, ?_, good_step g st, sh', nn m n⟩
    rw [show asks c.unixTimestamp.toNat ix = .sell (byteArrayReadU64 ix 1).toNat by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => by cases x.1), st]; rfl
  · have hk := tx.curve
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _, _, _, nn⟩ := claimCreator_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    refine ⟨⟨t, m⟩, ?_, good_step g st, sh', (nn m n).1⟩
    rw [show asks c.unixTimestamp.toNat ix = .claimCreator by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => x.2 (nn m n).2), st]; rfl
  · have hk := tx.curve
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _, _, _, nn⟩ := claimPad_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    refine ⟨⟨t, m⟩, ?_, good_step g st, sh', nn m n⟩
    rw [show asks c.unixTimestamp.toNat ix = .claimPad by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => by cases x.1), st]; rfl
  · have hk := tx.curve
    rw [ite_eq_left (by rw [h]; decide)] at hk
    obtain ⟨t, st, sh', _, _, nn⟩ := graduate_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    refine ⟨⟨t, _⟩, ?_, good_step g st, sh', nn m n⟩
    rw [show asks c.unixTimestamp.toNat ix = .graduate by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => by cases x.1), st]; rfl
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, st, sh', _, _, _, _, nn⟩ := held_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh
    refine ⟨⟨t, _⟩, ?_, good_step g st, sh', nn m n⟩
    rw [show asks c.unixTimestamp.toNat ix = .buyHeld c.unixTimestamp.toNat (byteArrayReadU64 ix 1).toNat by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => by cases x.1), st]; rfl
  · have hk := tx.curve
    rw [ite_eq_right (by rw [h]; decide)] at hk
    obtain ⟨t, _, _, st, sh', _, _, _, _, _, nn⟩ := release_whole tx.bounds tx.once room h tx.exec tx.changed tx.live g hk sh coin
    refine ⟨⟨t, m⟩, ?_, good_step g st, sh', nn m n⟩
    rw [show asks c.unixTimestamp.toNat ix = .release c.unixTimestamp.toNat (byteArrayReadU64 ix 1).toNat by unfold asks; rw [h]; rfl]
    unfold pstep; rw [ite_eq_right (fun x => by cases x.1), st]; rfl

/-- What everybody else can do to a coin without this program: nothing, or send it SOL, or send coins to its vault.
On the network this holds because only the program that owns an account can take its lamports or change its data, and
because only this program can sign for the vault. It is a hypothesis here. -/
structure Outside (c c' : Chain) (k : Pubkey) : Prop where
  both : ∀ a, c.accts k = some a → ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a.lamports.toNat ≤ a'.lamports.toNat ∧
    ∀ v, c.accts (byteArrayReadPubkey a.data 40) = some v → v.data.size = 165 →
      ∃ v', c'.accts (byteArrayReadPubkey a.data 40) = some v' ∧ v'.data.size = 165 ∧
        v.splAmount.toNat ≤ v'.splAmount.toNat ∧ v'.splAmount.toNat ≤ SUPPLY

theorem outside_step {c c' : Chain} {progId k : Pubkey} (o : Outside c c' k)
    {rent : Nat} {s : State} {m : Mark} (g : Good s) (sh : Shows c progId k rent s) (n : Notes c k m) :
    ∃ x y t, step s (.giftSol x) = some { s with sol := s.sol + x } ∧ step { s with sol := s.sol + x } (.giftCoins y) = some t ∧
      Shows c' progId k rent t ∧ Notes c' k m := by
  have stg := sh.more
  obtain ⟨a, ha, oa, za, b0, vS, vT, cF, pF, la, v, hv, zv, av⟩ := sh.curve
  obtain ⟨a', ha', oa', da', la', rest⟩ := o.both a ha
  obtain ⟨v', hv', zv', more, max⟩ := rest v hv zv
  have mx := g.vaultMax
  refine ⟨a'.lamports.toNat - a.lamports.toNat, v'.splAmount.toNat - v.splAmount.toNat, _, rfl,
    by simp only [step]; exact ite_eq_left (by unfold State.out; dsimp only; omega), ⟨sh.rentPos, ?_, a', ha', oa'.trans oa, ?_⟩, ?_⟩
  · intro x hx
    rw [ha'] at hx; cases hx
    rw [da']; exact stg a ha
  · rw [da']
    exact ⟨za, b0, vS, vT, cF, pF, by dsimp only; omega, v', hv', zv', by dsimp only; omega⟩
  · intro x hx
    rw [ha'] at hx; cases hx
    rw [da']; exact n a ha

/-- **Every history of a coin.** It begins with an accepted launch; after that come, in any order and number, accepted
transactions to the program for this coin and whatever everybody else does. `T` is any number that the network's clock
never passed (`2 ^ 64` asks for nothing); the clock may stand still or go back. `rent` is the deposit at the launch, `cfg`
and `patient` are what the creator picked in it. -/
inductive History (progId k : Pubkey) (T : Nat) (cfg : Choices) (patient : Bool) : Chain → Nat → Prop where
  | launch {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (tx : Accepted c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 0) (is : cfg = picked ix) (is' : patient = pickedPatient ix) :
      History progId k T cfg patient c' (c.acctOrEmpty k).lamports.toNat
  | next {c c' : Chain} {rent : Nat} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : History progId k T cfg patient c rent) (coin : Coin c k) (clock : c.unixTimestamp.toNat ≤ T)
      (tx : Accepted c c' progId k metas signers ix) : History progId k T cfg patient c' rent
  | outside {c c' : Chain} {rent : Nat} (before : History progId k T cfg patient c rent) (o : Outside c c' k) :
      History progId k T cfg patient c' rent

/-- What the chain shows of a coin: the account, its vault and its note hold the numbers of `p`. -/
def Is (c : Chain) (progId k : Pubkey) (rent : Nat) (p : Rules.Coin) : Prop := Shows c progId k rent p.s ∧ Notes c k p.m

theorem outside_runs {c c' : Chain} {progId k : Pubkey} (o : Outside c c' k) {rent : Nat} {p : Rules.Coin} (g : Good p.s) (is : Is c progId k rent p) :
    ∃ q r now, pstep p now (.giftSol q) = some ⟨{ p.s with sol := p.s.sol + q }, p.m⟩ ∧
      (∃ y, pstep ⟨{ p.s with sol := p.s.sol + q }, p.m⟩ now (.giftCoins y) = some r) ∧ Is c' progId k rent r := by
  obtain ⟨x, y, t, s1, s2, sh, n⟩ := outside_step o g is.1 is.2
  refine ⟨x, ⟨t, p.m⟩, 0, ?_, ⟨y, ?_⟩, sh, n⟩
  · unfold pstep; rw [ite_eq_right (fun x => by cases x.1), s1]; rfl
  · unfold pstep; rw [ite_eq_right (fun x => by cases x.1), s2]; rfl

/-- **The whole program, every history.** Whatever happened to a coin since its launch, its accounts on the chain show a
state that the rules reach from the start with exactly the choices of the launch. So every promise that is proved about the
rules in `Promises/Rules.lean` and `Promises/Patient.lean` holds for the accounts. -/
theorem whole_history {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c : Chain} {rent : Nat}
    (h : History progId k T cfg patient c rent) :
    cfg.Ok ∧ (patient = true → cfg.graduates ≠ .never) ∧
    ∃ p, Runs (startWith cfg patient) p ∧ Rules.Until T (start cfg) p.s ∧ Is c progId k rent p := by
  induction h with
  | launch tx op is is' =>
    subst is; subst is'
    have hk := tx.curve
    rw [ite_eq_right (by rw [op]; decide)] at hk
    have room := (known_instruction tx.bounds tx.once tx.exec tx.changed).1
    obtain ⟨_, ok, sh, _, _, _, n, may⟩ := launch_whole tx.bounds tx.once room op tx.exec tx.changed tx.live hk
    exact ⟨ok, may, startWith _ _, .none, .none, sh, n⟩
  | @next c c' rent metas signers ix _ coin clock tx ih =>
    obtain ⟨ok, may, p, r, u, sh, n⟩ := ih
    obtain ⟨q, st, _, sh', n'⟩ := whole tx coin (good ok r.steps) sh n
    refine ⟨ok, may, q, .next _ _ r st, .next _ u (pstep_step st).1 fun now x e => ?_, sh', n'⟩
    unfold asks at e
    dsimp only at e
    repeat' split at e
    all_goals cases e
    exact clock
  | outside _ o ih =>
    obtain ⟨ok, may, p, r, u, is⟩ := ih
    obtain ⟨x, q, now, s1, ⟨y, s2⟩, is'⟩ := outside_runs o (good ok r.steps) is
    exact ⟨ok, may, q, .next _ _ (.next _ _ r s1) s2,
      .next _ (.next _ u (pstep_step s1).1 (fun _ _ e => by cases e)) (pstep_step s2).1 (fun _ _ e => by cases e), is'⟩

/-! ## The promises, read from the accounts -/

/-- **The choices are for good, on the chain.** In every later moment the account holds the fee, the way to grow, the dates,
the number at the start and the patience of the launch, byte for byte. -/
theorem choices_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c : Chain} {rent : Nat}
    (h : History progId k T cfg patient c rent) :
    ∃ a, c.accts k = some a ∧ (byteArrayReadU64 a.data 136).toNat = cfg.feeBps ∧ byteArrayRead a.data 3 = gradByte cfg.graduates ∧
      (byteArrayReadU64 a.data 144).toNat = cfg.cliff ∧ (byteArrayReadU64 a.data 152).toNat = cfg.stop ∧
      (byteArrayReadU64 a.data 176).toNat = cfg.v0 ∧ (byteArrayReadU64 a.data 184).toNat = if patient then 1 else 0 := by
  obtain ⟨_, _, p, r, _, sh, n⟩ := whole_history h
  obtain ⟨a, ha, _⟩ := sh.curve
  have m := sh.more a ha
  have e : p.s.cfg = cfg := choices_stay r.steps
  have f : p.m.on = patient := patience_stays r
  have o := (n a ha).on
  rw [e] at m; rw [f] at o
  exact ⟨a, ha, m.fee, m.graduates, m.cliff, m.stop, m.v0, o⟩

/-- **The money is there, on the chain.** At any moment after the launch the account holds, above its deposit, the real SOL
of the formula and every fee that waits; and the vault holds every coin of the formula and the held coins on top. -/
theorem covered_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c : Chain} {rent : Nat}
    (h : History progId k T cfg patient c rent) :
    ∃ a v pool, c.accts k = some a ∧ c.accts (byteArrayReadPubkey a.data 40) = some v ∧ byteArrayRead a.data 2 = stageByte pool ∧
      rent + ((byteArrayReadU64 a.data 104).toNat - gapSol cfg pool) + (byteArrayReadU64 a.data 120).toNat + (byteArrayReadU64 a.data 128).toNat ≤ a.lamports.toNat ∧
      ((byteArrayReadU64 a.data 112).toNat - gapTok cfg.graduates pool) + ((byteArrayReadU64 a.data 160).toNat - (byteArrayReadU64 a.data 168).toNat) ≤ v.splAmount.toNat := by
  obtain ⟨ok, _, p, r, _, sh, _⟩ := whole_history h
  obtain ⟨a, ha, _, _, _, vS, vT, cF, pF, la, v, hv, _, av⟩ := sh.curve
  have m := sh.more a ha
  have f := fees_are_extra ok r.steps
  have t := held_is_there ok r.steps
  have e : p.s.cfg = cfg := choices_stay r.steps
  rw [e] at f t
  exact ⟨a, v, p.s.pool, ha, hv, m.stage, by omega, by rw [vT, m.held, m.taken, av]; exact t⟩

/-- **Held coins never come early, on the chain.** As long as the network's clock has not passed `T`, the account has let
out at most what the dates of the launch allow at `T`: nothing before the cliff. -/
theorem held_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c : Chain} {rent : Nat}
    (h : History progId k T cfg patient c rent) :
    ∃ a, c.accts k = some a ∧ (byteArrayReadU64 a.data 168).toNat ≤ free cfg (byteArrayReadU64 a.data 160).toNat T := by
  obtain ⟨_, _, p, _, u, sh, _⟩ := whole_history h
  obtain ⟨a, ha, _⟩ := sh.curve
  have m := sh.more a ha
  exact ⟨a, ha, by rw [m.held, m.taken]; exact held_never_early u⟩

/-- **A coin that stays, stays, on the chain.** If the creator picked "never", the account always says "on its curve", and no
transaction that graduates it is ever accepted. -/
theorem stays_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c c' : Chain} {rent : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (h : History progId k T cfg patient c rent) (no : cfg.graduates = .never) :
    (∃ a, c.accts k = some a ∧ byteArrayRead a.data 2 = 1) ∧ (Accepted c c' progId k metas signers ix → Coin c k → byteArrayRead ix 0 ≠ 5) := by
  obtain ⟨ok, _, p, r, _, sh, n⟩ := whole_history h
  obtain ⟨a, ha, _⟩ := sh.curve
  obtain ⟨still_, none_⟩ := never_graduates r.steps no
  refine ⟨⟨a, ha, by rw [(sh.more a ha).stage, still_]; rfl⟩, fun tx coin op => ?_⟩
  obtain ⟨q, st, _⟩ := whole tx coin (good ok r.steps) sh n
  have := (pstep_step st).1
  rw [show asks c.unixTimestamp.toNat ix = .graduate by unfold asks; rw [op]; rfl, none_] at this
  cases this

/-- **Before the goal it is all refundable, on the chain.** While a coin with a goal has no pool, its account holds, above the
deposit, a lamport for every `rate` coins that are in people's wallets: all of them together can have the money back, at
the one price that everybody paid. And there is no fee in it. -/
theorem refundable_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c : Chain} {rent : Nat}
    (h : History progId k T cfg patient c rent) (w : cfg.graduates = .goal) {a : ChainAcct} (ha : c.accts k = some a) (new : byteArrayRead a.data 2 = 1) :
    ∃ v, c.accts (byteArrayReadPubkey a.data 40) = some v ∧
      SUPPLY - v.splAmount.toNat ≤ (a.lamports.toNat - rent) * cfg.rate ∧
      (byteArrayReadU64 a.data 120).toNat = 0 ∧ (byteArrayReadU64 a.data 128).toNat = 0 := by
  obtain ⟨ok, _, p, r, _, sh, _⟩ := whole_history h
  obtain ⟨a', ha', _, _, _, vS, vT, cF, pF, la, v, hv, _, av⟩ := sh.curve
  rw [ha] at ha'; cases ha'
  have st := (sh.more a ha).stage
  have e : p.s.cfg = cfg := choices_stay r.steps
  have early : p.s.early := ⟨by cases x : p.s.pool; · rfl
                                · rw [new, x] at st; exact absurd st (by decide), by rw [e]; exact w⟩
  obtain ⟨_, b, d⟩ := everybody_together ok r.steps early
  obtain ⟨_, f1, f2⟩ := (good ok r.steps).even early
  refine ⟨v, hv, ?_, cF.trans f1, pF.trans f2⟩
  rw [av, la, Nat.add_sub_cancel_left]
  exact Nat.le_trans b (Nat.mul_le_mul_right _ d)

/-- **The patient creator, on the chain.** When the network accepts the payout of the creator's fees of such a coin, its clock
shows at least a day more than a moment `t₀` from which on the coin had its pool and stood, after every instruction, at or
above the highest price before the pool. -/
theorem patient_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {c c' : Chain} {rent : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (h : History progId k T cfg true c rent) (coin : Coin c k) (tx : Accepted c c' progId k metas signers ix) (op : byteArrayRead ix 0 = 3) :
    ∃ p t₀, Is c progId k rent p ∧ Runs (startWith cfg true) p ∧ UpSince (startWith cfg true) t₀ p ∧ p.Up ∧ t₀ + 86400 ≤ c.unixTimestamp.toNat := by
  obtain ⟨ok, _, p, r, _, sh, n⟩ := whole_history h
  obtain ⟨q, st, _⟩ := whole tx coin (good ok r.steps) sh n
  rw [show asks c.unixTimestamp.toNat ix = .claimCreator by unfold asks; rw [op]; rfl] at st
  obtain ⟨t₀, le, u, up⟩ := paid_only_after_a_good_day r st
  exact ⟨p, t₀, ⟨sh, n⟩, r, u, up, Nat.le_trans le (seen_le _)⟩

/-! ## After graduation -/

/-- What happens to a coin from the chain `c₀` on: accepted transactions to the program for this coin and whatever
everybody else does, in any order and number. -/
inductive Later (progId k : Pubkey) (c₀ : Chain) : Chain → Prop where
  | now : Later progId k c₀ c₀
  | next {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
      (before : Later progId k c₀ c) (coin : Coin c k) (tx : Accepted c c' progId k metas signers ix) : Later progId k c₀ c'
  | outside {c c' : Chain} (before : Later progId k c₀ c) (o : Outside c c' k) : Later progId k c₀ c'

theorem later_runs {progId k : Pubkey} {c₀ c : Chain} {rent : Nat} {p : Rules.Coin} (g : Good p.s) (is : Is c₀ progId k rent p)
    (h : Later progId k c₀ c) : ∃ q, Runs p q ∧ Is c progId k rent q := by
  induction h with
  | now => exact ⟨p, .none, is⟩
  | next _ coin tx ih =>
    obtain ⟨q, r, sh, n⟩ := ih
    obtain ⟨x, st, _, sh', n'⟩ := whole tx coin (good_steps g r.steps) sh n
    exact ⟨x, .next _ _ r st, sh', n'⟩
  | outside _ o ih =>
    obtain ⟨q, r, is'⟩ := ih
    obtain ⟨x, y, now, s1, ⟨z, s2⟩, is2⟩ := outside_runs o (good_steps g r.steps) is'
    exact ⟨y, .next _ _ (.next _ _ r s1) s2, is2⟩

/-- An accepted graduation, in the words of the rules. -/
theorem graduated {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c₀ c₁ : Chain} {rent : Nat}
    {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h : History progId k T cfg patient c₀ rent) (tx : Accepted c₀ c₁ progId k m sg ix) (op : byteArrayRead ix 0 = 5) (coin : Coin c₀ k) :
    cfg.Ok ∧ ∃ p q, Runs (startWith cfg patient) p ∧ step p.s .graduate = some q.s ∧ Is c₁ progId k rent q := by
  obtain ⟨ok, _, p, r, _, sh, n⟩ := whole_history h
  obtain ⟨q, st, _, sh', n'⟩ := whole tx coin (good ok r.steps) sh n
  have := (pstep_step st).1
  rw [show asks c₀.unixTimestamp.toNat ix = .graduate by unfold asks; rw [op]; rfl] at this
  exact ⟨ok, p, q, r, this, sh', n'⟩

/-- **Once, on the chain.** After an accepted graduation, and whatever follows, there is no other one for this coin. -/
theorem once_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c₀ c₁ c c' : Chain} {rent : Nat}
    {m m' : List TxAccMeta} {sg sg' : List Pubkey} {ix ix' : ByteArray}
    (h : History progId k T cfg patient c₀ rent) (tx : Accepted c₀ c₁ progId k m sg ix) (op : byteArrayRead ix 0 = 5) (coin : Coin c₀ k)
    (after : Later progId k c₁ c) (coin' : Coin c k) (again : Accepted c c' progId k m' sg' ix') : byteArrayRead ix' 0 ≠ 5 := by
  intro op'
  obtain ⟨ok, p, q, r, st, is⟩ := graduated h tx op coin
  have g := good_step (good ok r.steps) st
  obtain ⟨x, rx, sh, n⟩ := later_runs g is after
  obtain ⟨y, sy, _⟩ := whole again coin' (good_steps g rx.steps) sh n
  have := (pstep_step sy).1
  rw [show asks c.unixTimestamp.toNat ix' = .graduate by unfold asks; rw [op']; rfl, graduates_once st rx.steps] at this
  cases this

/-- **The floor, on the chain.** At the moment when a coin graduates, its account says `n` lamports and `t` coins (at 104 and
112). At any later moment it holds more than its deposit by at least the share `t / SUPPLY` of `n`. And that is at least
0.5836 of the SOL that a curve started with, or half of a goal. No transaction by anybody can break it. -/
theorem floor_on_chain {progId k : Pubkey} {T : Nat} {cfg : Choices} {patient : Bool} {c₀ c₁ c : Chain} {rent : Nat}
    {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (h : History progId k T cfg patient c₀ rent) (tx : Accepted c₀ c₁ progId k m sg ix) (op : byteArrayRead ix 0 = 5) (coin : Coin c₀ k)
    (after : Later progId k c₁ c) :
    ∃ a, c.accts k = some a ∧
      (byteArrayReadU64 (c₁.acctOrEmpty k).data 104).toNat * (byteArrayReadU64 (c₁.acctOrEmpty k).data 112).toNat ≤ (a.lamports.toNat - rent) * SUPPLY ∧
      (cfg.graduates = .curve → 3502 * cfg.v0 ≤ 6000 * (a.lamports.toNat - rent)) ∧
      (cfg.graduates = .goal → cfg.v0 ≤ 2 * (a.lamports.toNat - rent)) := by
  obtain ⟨ok, p, q, r, st, is⟩ := graduated h tx op coin
  have g := good_step (good ok r.steps) st
  obtain ⟨x, rx, sh, _⟩ := later_runs g is after
  obtain ⟨A, hA, _, _, _, vS, vT, _⟩ := is.1.curve
  obtain ⟨a, ha, _, _, _, _, _, _, _, la, _⟩ := sh.curve
  obtain ⟨f1, f2⟩ := floor ok r.steps st rx.steps
  obtain ⟨g1, g2, _⟩ := floor_of_all ok r.steps st rx.steps
  have e : a.lamports.toNat - rent = x.s.sol := by omega
  refine ⟨a, ha, ?_⟩
  rw [acctOrEmpty_eq hA, vS, vT, e]
  refine ⟨Nat.le_trans f1 (Nat.mul_le_mul_right _ (by omega)), fun w => ?_, fun w => ?_⟩
  · have := g1 w; omega
  · have := g2 w; omega

end Promises.Whole
