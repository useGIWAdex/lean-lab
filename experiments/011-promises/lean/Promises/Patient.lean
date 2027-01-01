/-
  The fourth promise, on top of `Promises/Rules.lean`: a patient creator. The fees of such a coin reach its creator only
  while the pool has stood, for a whole day without a break, at or above every price that was paid before it opened.

  Nothing in `Rules.lean` changes. `pstep` is `step` with a clock, a note about the price next to the coin, and one more
  condition for one instruction. So everything proved there holds for these coins too.
-/
import Promises.Rules
namespace Promises.Rules

/-- One day, in seconds. -/
def DAY : Nat := 86400

/-- What the account of a coin notes: whether its creator is patient, the highest price before the pool (`topSol` lamports
for `topTok` coins), and since when the pool has been at or above it. 0 = it isn't. -/
structure Mark where
  on : Bool
  topSol : Nat
  topTok : Nat
  since : Nat

/-- The price `vSol / vTok` is below the noted one. Written without a division: nothing is rounded, and a tie is not below. -/
def Mark.Below (m : Mark) (vSol vTok : Nat) : Prop := vSol * m.topTok < m.topSol * vTok
instance (m : Mark) (a b : Nat) : Decidable (m.Below a b) := inferInstanceAs (Decidable (_ < _))

/-- The note after a trade or the graduation, which left `vSol` and `vTok`. `before`: the coin had no pool until now.
`pool`: it has one now. -/
def Mark.next (m : Mark) (before pool : Bool) (vSol vTok now : Nat) : Mark :=
  if m.on then
    { m with topSol := if before = true ∧ ¬ m.Below vSol vTok then vSol else m.topSol,
             topTok := if before = true ∧ ¬ m.Below vSol vTok then vTok else m.topTok,
             since := if pool = true ∧ ¬ m.Below vSol vTok then (if m.since = 0 then now else m.since) else 0 }
  else m

/-- The creator can be paid: not patient, or the good day is over. -/
def Mark.Pays (m : Mark) (pool : Bool) (now : Nat) : Prop := m.on = true → pool = true ∧ m.since ≠ 0 ∧ m.since + DAY ≤ now
instance (m : Mark) (p : Bool) (n : Nat) : Decidable (m.Pays p n) := inferInstanceAs (Decidable (_ → _))

/-- The instructions that change the price, and the graduation. -/
def Op.moves : Op → Bool
  | .buy _ | .sell _ | .buyHeld .. | .graduate => true
  | _ => false

deriving instance DecidableEq for Op

structure Coin where
  s : State
  m : Mark

def startWith (k : Choices) (patient : Bool) : Coin := ⟨start k, ⟨patient, 0, 0, 0⟩⟩

/-- What the program does with an instruction when the network's clock says `now`. -/
def pstep (p : Coin) (now : Nat) (op : Op) : Option Coin :=
  if op = .claimCreator ∧ ¬ p.m.Pays p.s.pool now then none else
  match step p.s op with
  | none => none
  | some t => some ⟨t, if op.moves then p.m.next (!p.s.pool) t.pool t.vSol t.vTok now else p.m⟩

theorem pstep_step {p q : Coin} {now : Nat} {op : Op} (h : pstep p now op = some q) : step p.s op = some q.s ∧
    q.m = (if op.moves then p.m.next (!p.s.pool) q.s.pool q.s.vSol q.s.vTok now else p.m) ∧
    (op = .claimCreator → p.m.Pays p.s.pool now) := by
  unfold pstep at h
  split at h
  · cases h
  · rename_i n
    cases e : step p.s op with
    | none => rw [e] at h; cases h
    | some t => rw [e] at h; cases h; exact ⟨rfl, rfl, fun o => Decidable.byContradiction fun x => n ⟨o, x⟩⟩

/-- Any number of instructions, each at its own time. Times may come in any order: no clock is trusted here. -/
inductive Runs (p : Coin) : Coin → Prop
  | none : Runs p p
  | next {q r : Coin} (now : Nat) (op : Op) : Runs p q → pstep q now op = some r → Runs p r

theorem Runs.trans {p q r : Coin} (a : Runs p q) (b : Runs q r) : Runs p r := by
  induction b with
  | none => exact a
  | next now op _ e ih => exact .next now op ih e

/-- **Nothing above is lost.** A history of such a coin is a history of `Rules.lean`, so every promise there holds. -/
theorem Runs.steps {p q : Coin} (h : Runs p q) : Steps p.s q.s := by
  induction h with
  | none => exact .none
  | next _ op _ e ih => exact .next op ih (pstep_step e).1

/-- **25. It never stops a sale**, or anything else but the creator's own pay: whatever the clock says, every other
instruction is accepted exactly when `Rules.lean` accepts it. -/
theorem only_pay_waits {p : Coin} {now : Nat} {op : Op} {t : State} (n : op ≠ .claimCreator) (h : step p.s op = some t) :
    ∃ q, pstep p now op = some q ∧ q.s = t := by
  unfold pstep
  rw [ite_eq_right (fun x => n x.1), h]
  exact ⟨_, rfl, rfl⟩

theorem patient_can_sell {k : Choices} {patient : Bool} {p : Coin} (ok : k.Ok) (r : Runs (startWith k patient) p) (now : Nat) {c : Nat}
    (h0 : 0 < c) (hw : Whole p.s c) (h : c ≤ p.s.out) : ∃ q, pstep p now (.sell c) = some q ∧ p.s.sol = q.s.sol + pays p.s c := by
  obtain ⟨t, a, b⟩ := can_always_sell ok r.steps h0 hw h
  obtain ⟨q, e, rfl⟩ := only_pay_waits (now := now) (by intro x; cases x) a
  exact ⟨q, e, b⟩

/-- A coin whose creator isn't patient is a coin of `Rules.lean`, and nothing is noted. -/
theorem not_patient {p : Coin} {now : Nat} {op : Op} (off : p.m.on = false) : pstep p now op = (step p.s op).map (⟨·, p.m⟩) := by
  unfold pstep
  rw [ite_eq_right (fun x => x.2 fun y => by rw [off] at y; cases y)]
  cases step p.s op with
  | none => rfl
  | some t =>
    show some _ = some _
    congr 2
    split
    · unfold Mark.next; rw [off]; rfl
    · rfl

/-- The choice is for good, like the others. -/
theorem patience_stays {p q : Coin} (h : Runs p q) : q.m.on = p.m.on := by
  induction h with
  | none => rfl
  | next _ op _ e ih =>
    rw [(pstep_step e).2.1]
    split
    · unfold Mark.next; split <;> exact ih
    · exact ih

/-- The coin has a pool, and its price is not below the noted one. -/
def Coin.Up (p : Coin) : Prop := p.s.pool = true ∧ ¬ p.m.Below p.s.vSol p.s.vTok

/-- From the time `t₀` on the coin has been up after every instruction. -/
inductive UpSince (p₀ : Coin) (t₀ : Nat) : Coin → Prop
  | first {p q : Coin} (op : Op) : Runs p₀ p → pstep p t₀ op = some q → q.Up → UpSince p₀ t₀ q
  | next {p q : Coin} (now : Nat) (op : Op) : UpSince p₀ t₀ p → pstep p now op = some q → q.Up → UpSince p₀ t₀ q

/-- In the pool the noted price doesn't change any more. -/
theorem top_fixed {p q : Coin} {now : Nat} {op : Op} (h : pstep p now op = some q) (pool : p.s.pool = true) :
    q.m.topSol = p.m.topSol ∧ q.m.topTok = p.m.topTok := by
  rw [(pstep_step h).2.1]
  split
  · unfold Mark.next; rw [pool]; split <;> simp
  · exact ⟨rfl, rfl⟩

/-- An instruction that doesn't move the price leaves pool and price as they are. -/
theorem still {s t : State} {op : Op} (h : step s op = some t) (n : op.moves = false) : t.pool = s.pool ∧ t.vSol = s.vSol ∧ t.vTok = s.vTok := by
  cases op <;> first | (exact absurd (show true = false from n) (by decide)) | skip
  all_goals simp only [step] at h; (try split at h) <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

/-- Nothing is noted about a coin whose creator isn't patient. -/
theorem never_noted {k : Choices} {patient : Bool} {p : Coin} (r : Runs (startWith k patient) p) (off : ¬ p.m.on = true) : p.m.since = 0 := by
  have all := patience_stays r
  induction r with
  | none => rfl
  | @next q r now op before e ih =>
    have same := patience_stays before
    have off' : ¬ q.m.on = true := fun x => off (all.trans (same.symm.trans x))
    rw [(pstep_step e).2.1]
    split
    · unfold Mark.next; rw [ite_eq_right off']; exact ih off' same
    · exact ih off' same

/-- The note tells the truth: if it says "since `t`", then at `t` an instruction left the pool at or above the noted
price, and so did every one after it. -/
theorem since_is_true {k : Choices} {patient : Bool} {p : Coin} (r : Runs (startWith k patient) p) (h : p.m.since ≠ 0) :
    UpSince (startWith k patient) p.m.since p := by
  induction r with
  | none => exact absurd rfl h
  | @next q r now op before e ih =>
    obtain ⟨st, mk, _⟩ := pstep_step e
    by_cases mv : op.moves = true
    · rw [ite_eq_left mv] at mk
      unfold Mark.next at mk
      by_cases on : q.m.on = true
      · rw [ite_eq_left on] at mk
        by_cases up : r.s.pool = true ∧ ¬ q.m.Below r.s.vSol r.s.vTok
        · have rup : r.Up := by
            refine ⟨up.1, ?_⟩
            rw [mk]
            unfold Mark.Below
            dsimp only
            split
            · exact Nat.lt_irrefl _
            · exact up.2
          by_cases z : q.m.since = 0
          · have : r.m.since = now := by rw [mk]; dsimp only; rw [ite_eq_left up, ite_eq_left z]
            rw [this]
            exact .first op before e rup
          · have : r.m.since = q.m.since := by rw [mk]; dsimp only; rw [ite_eq_left up, ite_eq_right z]
            rw [this]
            exact .next now op (ih z) e rup
        · exact absurd (show r.m.since = 0 by rw [mk]; dsimp only; rw [ite_eq_right up]) h
      · rw [ite_eq_right on] at mk
        rw [mk] at h ⊢
        exact absurd (never_noted before on) h
    · rw [ite_eq_right mv] at mk
      obtain ⟨a, b, c⟩ := still st (by simpa using mv)
      rw [mk] at h ⊢
      have u := ih h
      have qu : q.Up := by cases u <;> assumption
      exact .next now op u e ⟨a.trans qu.1, by rw [mk, b, c]; exact qu.2⟩

/-- **26. Paid only after a good day.** Whenever the creator of a patient coin is paid, at a time `now`, there is a time at
least a day earlier from which on the coin had its pool and stood at or above the noted price after every instruction. In
every history, with clocks that run as they like. -/
theorem paid_only_after_a_good_day {k : Choices} {p q : Coin} {now : Nat} (r : Runs (startWith k true) p)
    (h : pstep p now .claimCreator = some q) : ∃ t₀, t₀ + DAY ≤ now ∧ UpSince (startWith k true) t₀ p ∧ p.Up := by
  have on : p.m.on = true := (patience_stays r)
  obtain ⟨_, a, b⟩ := (pstep_step h).2.2 rfl on
  have u := since_is_true r a
  exact ⟨_, b, u, by cases u <;> assumption⟩

/-- So buying the price up and claiming in the same moment is refused. If the coin was below just before, then after any one
instruction at the time `now`, no claim at that time is accepted. -/
theorem no_quick_claim {k : Choices} {p q : Coin} {now : Nat} {op : Op} (r : Runs (startWith k true) p) (low : ¬ p.Up)
    (h : pstep p now op = some q) : pstep q now .claimCreator = none := by
  cases e : pstep q now .claimCreator with
  | none => rfl
  | some x =>
    exfalso
    have on : q.m.on = true := patience_stays (.next _ op r h)
    obtain ⟨_, a, b⟩ := (pstep_step e).2.2 rfl on
    have z : p.m.since = 0 := Decidable.byContradiction fun n => low (by have u := since_is_true r n; cases u <;> assumption)
    have : q.m.since = 0 ∨ q.m.since = now := by
      rw [(pstep_step h).2.1]
      split
      · unfold Mark.next
        rw [z]
        split
        · dsimp only
          split
          · right; simp
          · left; rfl
        · left; exact z
      · left; exact z
    have : DAY = 86400 := rfl
    omega

/-- A price of `a / b` (SOL for coins) is at most the noted one. -/
def Mark.Covers (m : Mark) (a b : Nat) : Prop := 0 < m.topTok ∧ a * m.topTok ≤ m.topSol * b

/-- At most the noted price, which is at most `v / t`: so at most `v / t`. -/
theorem chain_ {a b v t S T : Nat} (pos : 0 < T) (h : a * T ≤ S * b) (h' : S * t ≤ v * T) : a * t ≤ v * b := by
  refine Nat.le_of_mul_le_mul_right (c := T) ?_ pos
  calc a * t * T = a * T * t := Nat.mul_right_comm ..
    _ ≤ S * b * t := Nat.mul_le_mul_right _ h
    _ = S * t * b := Nat.mul_right_comm ..
    _ ≤ v * T * b := Nat.mul_le_mul_right _ h'
    _ = v * b * T := Nat.mul_right_comm ..

/-- The noted price only goes up. -/
theorem covers_next {m : Mark} {before pool : Bool} {v t now a b : Nat} (on : m.on = true) (ht : 0 < t)
    (h : m.Covers a b) : (m.next before pool v t now).Covers a b := by
  unfold Mark.next
  rw [ite_eq_left on]
  unfold Mark.Covers at *
  dsimp only
  split
  · rename_i x
    have up := x.2
    unfold Mark.Below at up
    exact ⟨ht, chain_ h.1 h.2 (by omega)⟩
  · exact h

theorem pool_same {s t : State} {op : Op} (h : step s op = some t) (n : op ≠ .graduate) : t.pool = s.pool := by
  cases op <;> first | (exact absurd rfl n) | skip
  all_goals simp only [step] at h; (try split at h) <;> cases h <;> rfl

theorem buy_shape {s t : State} {l : Nat} (h : step s (.buy l) = some t) :
    t.pool = s.pool ∧ t.vSol = s.vSol + net (bpsNow s) l ∧ t.vTok = s.vTok - buyCoins s l := by
  simp only [step] at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl⟩

/-- There is a noted price, or nothing is noted at all. -/
theorem noted {k : Choices} {patient : Bool} {p : Coin} (ok : k.Ok) (r : Runs (startWith k patient) p) : p.m.topTok = 0 → p.m.topSol = 0 := by
  induction r with
  | none => intro _; rfl
  | next _ op r e ih =>
    obtain ⟨st, mk, _⟩ := pstep_step e
    have pos := (good_step (good ok r.steps) st).tokPos
    rw [mk]
    split
    · unfold Mark.next
      split
      · dsimp only; split
        · intro z; omega
        · exact ih
      · exact ih
    · exact ih

/-- And before the pool it is at least the price right now. -/
theorem covers_now {m : Mark} {pool : Bool} {v t now : Nat} (on : m.on = true) (ht : 0 < t) (sane : m.topTok = 0 → m.topSol = 0) : (m.next true pool v t now).Covers v t := by
  unfold Mark.next
  rw [ite_eq_left on]
  unfold Mark.Covers
  dsimp only
  split
  · exact ⟨ht, Nat.le_refl _⟩
  · rename_i x
    have low : m.Below v t := Decidable.byContradiction fun n => x ⟨rfl, n⟩
    unfold Mark.Below at low
    refine ⟨Nat.pos_of_ne_zero fun z => ?_, by omega⟩
    rw [sane z, z] at low; simp at low

theorem covers_runs {p q : Coin} {a b : Nat} (on : p.m.on = true) (g : Good p.s) (r : Runs p q) (h : p.m.Covers a b) : q.m.Covers a b := by
  induction r with
  | none => exact h
  | next _ op r e ih =>
    obtain ⟨st, mk, _⟩ := pstep_step e
    rw [mk]
    split
    · exact covers_next ((patience_stays r).trans on) (good_step (good_steps g r.steps) st).tokPos ih
    · exact ih

/-- What a buyer on a curve pays for a coin is at most the price that the buy leaves (up to the one unit that is rounded
off: `+ 1` is a millionth of a coin). -/
theorem paid_at_most (v t x : Nat) : x * (t - coinsFor v t x) ≤ (v + x) * (coinsFor v t x + 1) := by
  by_cases z : v + x = 0
  · have : x = 0 := by omega
    rw [this, Nat.zero_mul]; exact Nat.zero_le _
  have h := Nat.lt_div_mul_add (a := x * t) (b := v + x) (by omega)
  have m : x * (t - coinsFor v t x) ≤ x * t := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold coinsFor at *
  rw [Nat.mul_comm (v + x), Nat.add_mul, Nat.one_mul]
  omega

/-- **27. Then nobody who bought before the pool paid more than the price is.** Take any buy before the coin had its pool,
and any later moment at which the creator can be paid (`Up`, see 26). The price then, `vSol / vTok`, is at least what that
buyer paid for a coin, without the fee. With a goal this is exact. On a curve it holds up to the rounding of the buy, one
millionth of a coin. -/
theorem nobody_paid_more {k : Choices} {q r p : Coin} {now l : Nat} (ok : k.Ok) (h : Runs (startWith k true) q) (new : q.s.pool = false)
    (b : pstep q now (.buy l) = some r) (later : Runs r p) (up : p.Up) :
    net (bpsNow q.s) l * p.s.vTok ≤ p.s.vSol * (buyCoins q.s l + 1) ∧
    (k.graduates = .goal → l * p.s.vTok ≤ p.s.vSol * buyCoins q.s l) := by
  have gq := good ok h.steps
  obtain ⟨st, mk, _⟩ := pstep_step b
  have gr := good_step gq st
  have onq : q.m.on = true := patience_stays h
  have onr : r.m.on = true := patience_stays (.next _ _ h b)
  have cq := choices_stay h.steps
  have low : p.m.topSol * p.s.vTok ≤ p.s.vSol * p.m.topTok := by have := up.2; unfold Mark.Below at this; omega
  have goal : k.graduates = .goal → l * p.s.vTok ≤ p.s.vSol * buyCoins q.s l := by
    intro w
    have e : q.s.early := ⟨new, by rw [cq]; exact w⟩
    have bc : buyCoins q.s l = l * k.rate := by rw [show buyCoins q.s l = l * q.s.cfg.rate from ite_eq_left e, cq]
    have rr : Runs (startWith k true) r := .next _ _ h b
    have fresh : p.s.pool = true → p.m.Covers k.v0 HALF := by
      clear up low
      have rp : r.s.pool = false := by
        rw [(buy_shape st).1]; exact new
      induction later with
      | none => intro x; rw [rp] at x; cases x
      | @next x y now op a e ih =>
        intro yp
        obtain ⟨sx, mx, _⟩ := pstep_step e
        have gx := good_steps gr a.steps
        cases xp : x.s.pool with
        | true =>
          rw [mx]
          split
          · exact covers_next ((patience_stays a).trans onr) (good_step gx sx).tokPos (ih xp)
          · exact ih xp
        | false =>
          have rx := rr.trans a
          have isG : op = .graduate := by
            exact Decidable.byContradiction fun n => by rw [pool_same sx n, xp] at yp; cases yp
          subst isG
          obtain ⟨_, a1, a2, _⟩ := opens_at_that_price ok rx.steps w sx
          rw [mx, ite_eq_left (show Op.moves .graduate = true from rfl), xp, ← a1, ← a2]
          exact covers_now ((patience_stays a).trans onr) (good_step gx sx).tokPos (noted ok rx)
    obtain ⟨pos, c⟩ := fresh up.1
    have f := chain_ pos c low
    have hr := rate_goal ok w
    have v := ok.v0Low
    rw [← hr, Nat.mul_left_comm] at f
    have f' := Nat.le_of_mul_le_mul_left f (show 0 < k.v0 by omega)
    rw [bc, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ f'
  refine ⟨?_, goal⟩
  by_cases e : q.s.early
  · have f := goal (by rw [← cq]; exact e.2)
    have n : net (bpsNow q.s) l ≤ l := Nat.sub_le _ _
    exact Nat.le_trans (Nat.mul_le_mul_right _ n) (Nat.le_trans f (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · have bc : buyCoins q.s l = coinsFor q.s.vSol q.s.vTok (net (bpsNow q.s) l) := ite_eq_right e
    have shape : r.s.vSol = q.s.vSol + net (bpsNow q.s) l ∧ r.s.vTok = q.s.vTok - buyCoins q.s l := by
      exact (buy_shape st).2
    have c : r.m.Covers r.s.vSol r.s.vTok := by
      rw [mk, ite_eq_left (show (Op.buy l).moves = true from rfl), new]
      exact covers_now onq gr.tokPos (noted ok h)
    obtain ⟨pos, c⟩ := covers_runs onr gr later c
    have f := chain_ pos c low
    have a := paid_at_most q.s.vSol q.s.vTok (net (bpsNow q.s) l)
    rw [← bc, ← shape.1, ← shape.2] at a
    exact chain_ (a := net (bpsNow q.s) l) (S := r.s.vSol) (T := r.s.vTok) gr.tokPos a f

/-- It isn't empty: with a goal of 1 SOL, after one buy of 1 SOL and the graduation at the time 5, the creator can be paid
at 86,405 and not a second earlier. -/
example : ∃ a b, pstep (startWith ⟨100, .goal, 0, 0, 1000000000⟩ true) 1 (.buy 1000000000) = some a ∧ pstep a 5 .graduate = some b ∧
    pstep b 86404 .claimCreator = none ∧ (pstep b 86405 .claimCreator).isSome := by
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩ <;> decide

end Promises.Rules
