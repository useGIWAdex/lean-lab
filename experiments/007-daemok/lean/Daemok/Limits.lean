/-
  The risk limits of Daemok's trading crew (giwadex.com/daemok), as a model of the code that runs there.
  Money is whole micro-dollars. A price is whatever the market says: a held coin's value can become any number, zero included.
-/
namespace Daemok

abbrev start : Nat := 1000000000      -- $1,000
abbrev day   : Nat := 86400           -- seconds
abbrev maxPos : Nat := 5
abbrev cent  : Nat := 10000
abbrev least : Nat := 1000000         -- $1, the smallest buy

structure Pos where
  s0   : Nat            -- the size bought
  sz   : Nat            -- what is left of it (half, after the half sale)
  v    : Nat            -- what the rest is worth now
  got  : Nat            -- what came back from the half sale
  half : Bool           -- half was sold
  deriving Repr

structure Acct where
  cash : Nat
  pos  : List Pos
  eq   : List (Nat × Nat)            -- (time, worth), one for every look
  now  : Nat
  brk  : Option (Nat × Nat)          -- this minute's look: (worth, the day's highest)
  -- kept only for the statements below, no rule reads them
  done : Int                         -- profit of the closed trades, costs included
  top  : Nat                         -- the highest worth ever looked at
  n    : Nat                         -- buys since the last look
  deriving Repr

def values (l : List Pos) : Nat := (l.map Pos.v).sum
def worth (a : Acct) : Nat := a.cash + values a.pos

/-- The highest worth of the last 24 hours, now included. -/
def high (eq : List (Nat × Nat)) (now w : Nat) : Nat :=
  eq.foldl (fun m q => if q.1 + day > now then max m q.2 else m) w

/-- 3 % or more under the day's highest. -/
def braked (w hi : Nat) : Prop := w * 100 ≤ hi * 97
instance (w hi : Nat) : Decidable (braked w hi) := inferInstanceAs (Decidable (_ ≤ _))

/-- `risk` is 16 for today's rules (1 % over a 14 % stop and two costs) and 12 for the new ones (a 10 % stop). -/
def size (risk w cash liq : Nat) (half : Bool) (bw bhi : Nat) : Nat :=
  let s := (30 * bw - 29 * bhi) * min (w / risk) (w / 20) / bhi
  let s := if half then s / 2 else s
  let s := min s (min (liq / 200) (cash * 100 / 101))
  let s := s / cent * cent
  if s < least then 0 else s

def back (v : Nat) : Nat := v * 99 / 100
def paid (s : Nat) : Nat := s * 101 / 100
/-- What is still out for a position: paid for it, less what the half sale brought back. -/
def net (p : Pos) : Int := (paid p.s0 : Int) - p.got
def nets (l : List Pos) : Int := (l.map net).sum

inductive Act
  | price (f : Nat → Nat)            -- the market moves: the i-th coin held is worth f i
  | sell (i : Nat)
  | half (i : Nat)
  | look (t : Nat)                   -- the start of a minute: worth, the day's highest, the brake
  | buy (liq : Nat) (half : Bool)

def begin : Acct := ⟨start, [], [], 0, none, 0, start, 0⟩

def step (risk : Nat) (a : Acct) : Act → Option Acct
  | .price f => some { a with pos := a.pos.mapIdx (fun i p => { p with v := f i }), brk := none }
  | .sell i =>
    match a.pos[i]? with
    | none => none
    | some p => some { a with cash := a.cash + back p.v, pos := a.pos.eraseIdx i, brk := none,
                              done := a.done + (back p.v : Int) - net p }
  | .half i =>
    match a.pos[i]? with
    | none => none
    | some p =>
      if p.half = true ∨ p.v * 10 < p.sz * 13 then none
      else some { a with cash := a.cash + back (p.v / 2), brk := none,
                         pos := a.pos.set i { p with sz := p.sz / 2, v := p.v - p.v / 2, got := back (p.v / 2), half := true } }
  | .look t =>
    if t < a.now then none
    else some { a with now := t, eq := (t, worth a) :: a.eq, brk := some (worth a, high a.eq t (worth a)),
                       top := max a.top (worth a), n := 0 }
  | .buy liq half =>
    match a.brk with
    | none => none
    | some (bw, bhi) =>
      if braked bw bhi ∨ a.pos.length ≥ maxPos then none
      else
        let s := size risk (worth a) a.cash liq half bw bhi
        if s = 0 then none
        else some { a with cash := a.cash - paid s, pos := ⟨s, s, s, 0, false⟩ :: a.pos, n := a.n + 1 }

/-- Every account the rules can lead to, whatever the market does. -/
inductive Reach (risk : Nat) : Acct → Prop
  | begin : Reach risk begin
  | step {a b : Acct} (x : Act) : Reach risk a → step risk a x = some b → Reach risk b

/-! ### the size -/

theorem size_spec {risk w cash liq half bw bhi s} (h : size risk w cash liq half bw bhi = s) (h0 : s ≠ 0) :
    least ≤ s ∧ (∃ q, s = cent * q) ∧ s * bhi ≤ (30 * bw - 29 * bhi) * (w / 20) ∧ s * 200 ≤ liq ∧ paid s ≤ cash := by
  unfold size at h
  simp only at h
  generalize hx : (30 * bw - 29 * bhi) * min (w / risk) (w / 20) / bhi = x at h
  generalize hy : (if half = true then x / 2 else x) = y at h
  have hyx : y ≤ x := by subst hy; split <;> omega
  split at h
  · exact absurd h.symm h0
  · rename_i hl
    generalize hq : min y (min (liq / 200) (cash * 100 / 101)) / cent = q at h hl
    have e : cent = 10000 := rfl
    rw [e] at h hl hq
    refine ⟨by omega, ⟨q, by rw [e]; omega⟩, ?_, by omega, by unfold paid; omega⟩
    have h1 : s ≤ x := by omega
    calc s * bhi ≤ x * bhi := Nat.mul_le_mul_right _ h1
      _ ≤ (30 * bw - 29 * bhi) * min (w / risk) (w / 20) := by rw [← hx]; exact Nat.div_mul_le_self _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

/-- The size is 5 % of the account at most. -/
theorem size_cap {risk w cash liq half bw bhi s} (h : size risk w cash liq half bw bhi = s) (h0 : s ≠ 0)
    (hb : bw ≤ bhi) (hr : ¬ braked bw bhi) : s * 20 ≤ w := by
  obtain ⟨_, _, h1, _, _⟩ := size_spec h h0
  have hp : 0 < bhi := by unfold braked at hr; omega
  have h2 : s * bhi ≤ (w / 20) * bhi := by
    rw [Nat.mul_comm (w / 20)]; exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  have := Nat.le_of_mul_le_mul_right h2 hp
  omega

/-! ### lists -/

theorem nets_erase : ∀ (l : List Pos) (i : Nat) (p : Pos), l[i]? = some p → nets (l.eraseIdx i) = nets l - net p
  | [], _, _, h => by simp at h
  | a :: l, 0, p, h => by simp at h; subst h; simp [nets]; omega
  | a :: l, i+1, p, h => by
    have := nets_erase l i p (by simpa using h)
    simp [nets] at this ⊢; omega

theorem nets_set : ∀ (l : List Pos) (i : Nat) (p q : Pos), l[i]? = some p → nets (l.set i q) = nets l - net p + net q
  | [], _, _, _, h => by simp at h
  | a :: l, 0, p, q, h => by simp at h; subst h; simp [nets]; omega
  | a :: l, i+1, p, q, h => by
    have := nets_set l i p q (by simpa using h)
    simp [nets] at this ⊢; omega

theorem nets_price (f : Nat → Nat) : ∀ (l : List Pos), nets (l.mapIdx (fun i p => { p with v := f i })) = nets l := by
  intro l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have := ih (fun i => f (i+1))
    simp [nets, List.mapIdx_cons] at this ⊢
    simp [net] at this ⊢; omega

theorem high_ge (now : Nat) : ∀ (eq : List (Nat × Nat)) (w : Nat), w ≤ high eq now w
  | [], w => by simp [high]
  | q :: eq, w => by
    have := high_ge now eq (if q.1 + day > now then max w q.2 else w)
    simp only [high, List.foldl_cons] at this ⊢
    split at this <;> split <;> omega

theorem high_mem (now : Nat) : ∀ (eq : List (Nat × Nat)) (w : Nat) (q : Nat × Nat), q ∈ eq → q.1 + day > now → q.2 ≤ high eq now w
  | [], _, _, h, _ => by simp at h
  | r :: eq, w, q, h, ht => by
    simp only [high, List.foldl_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; rw [ite_eq_left ht]
      exact Nat.le_trans (Nat.le_max_right _ _) (high_ge now eq _)
    · exact high_mem now eq _ q h ht

/-! ### what always holds -/

structure Inv (a : Acct) : Prop where
  len  : a.pos.length ≤ maxPos
  sum  : (a.cash : Int) + nets a.pos = start + a.done
  szs  : ∀ p ∈ a.pos, p.s0 * 20 ≤ a.top
  gots : ∀ p ∈ a.pos, p.half = false → p.got = 0
  brk  : ∀ bw bhi, a.brk = some (bw, bhi) →
           bw ≤ bhi ∧ bw ≤ a.top ∧ worth a ≤ bw ∧ bw * 2000 ≤ worth a * 2000 + a.n * bw ∧ a.n ≤ a.pos.length

set_option maxRecDepth 20000 in
theorem fee_ok {W B M N F : Nat} (e1 : N = M + B) (b4 : B * 2000 ≤ W * 2000 + M) (e2 : F * 2000 ≤ B) (e3 : F ≤ W) :
    B * 2000 ≤ (W - F) * 2000 + N := by omega

set_option maxRecDepth 20000 in
theorem inv_step {risk a b x} (i : Inv a) (h : step risk a x = some b) : Inv b := by
  cases x with
  | price f =>
    simp only [step, Option.some.injEq] at h; subst h
    refine ⟨by simpa using i.len, by simpa [nets_price] using i.sum, ?_, ?_, by simp⟩ <;> intro p hp <;> obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hp
    · exact i.szs (a.pos[k]) (List.getElem_mem hk)
    · exact i.gots (a.pos[k]) (List.getElem_mem hk)
  | sell k =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i p hp
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, ?_, fun q hq => i.szs q (List.mem_of_mem_eraseIdx hq),
        fun q hq => i.gots q (List.mem_of_mem_eraseIdx hq), by simp⟩
      · exact Nat.le_trans (List.length_eraseIdx_le _ _) i.len
      · have := nets_erase _ _ _ hp; have := i.sum; simp only; omega
  | half k =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i hh
        simp only [Option.some.injEq] at h; subst h
        refine ⟨by simpa using i.len, ?_, ?_, ?_, by simp⟩
        · have g := i.gots p (List.mem_of_getElem? hp) (by cases hq : p.half <;> simp_all)
          have := i.sum
          simp only [nets_set _ _ _ _ hp, net]; omega
        · intro q hq
          rcases List.mem_or_eq_of_mem_set hq with hq | rfl
          · exact i.szs q hq
          · exact i.szs p (List.mem_of_getElem? hp)
        · intro q hq e
          rcases List.mem_or_eq_of_mem_set hq with hq | rfl
          · exact i.gots q hq e
          · simp at e
  | look t =>
    simp only [step] at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨i.len, i.sum, fun p hp => Nat.le_trans (i.szs p hp) (Nat.le_max_left _ _), i.gots, ?_⟩
      intro bw bhi e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨high_ge _ _ _, Nat.le_max_right _ _, Nat.le_refl _, ?_, Nat.zero_le _⟩
      simp [worth]
  | buy liq half =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i bw bhi hb
      split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · rename_i h0
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨b1, b2, b3, b4, b5⟩ := i.brk _ _ hb
          generalize hs : size risk (worth a) a.cash liq half bw bhi = s at h0 ⊢
          have hcap := size_cap hs h0 b1 (fun h => hc (Or.inl h))
          obtain ⟨_, ⟨q, hq⟩, _, _, hpay⟩ := size_spec hs h0
          have e : cent = 10000 := rfl
          rw [e] at hq
          have hp : paid s = 10100 * q := by unfold paid; omega
          have hw : a.cash - paid s + (s + values a.pos) = worth a - 100 * q := by unfold worth at *; omega
          refine ⟨by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_⟩
          · have := i.sum
            simp [nets, net] at this ⊢; omega
          · intro p hp'
            rcases List.mem_cons.1 hp' with rfl | hp'
            · simp only; omega
            · exact i.szs p hp'
          · intro p hp' e
            rcases List.mem_cons.1 hp' with rfl | hp'
            · rfl
            · exact i.gots p hp' e
          · intro x y e'
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at e'
            obtain ⟨rfl, rfl⟩ := e'
            have hw' : worth { a with cash := a.cash - paid s, pos := ⟨s, s, s, 0, false⟩ :: a.pos, n := a.n + 1 } = worth a - 100 * q := by
              simp only [worth, values, List.map_cons, List.sum_cons] at hw ⊢; exact hw
            rw [hw']
            refine ⟨b1, b2, by omega, ?_, by simp only [List.length_cons]; omega⟩
            have e1 : (a.n + 1) * bw = a.n * bw + bw := Nat.succ_mul _ _
            have e2 : 100 * q * 2000 ≤ bw := by omega
            have e3 := fee_ok e1 b4 e2 (show 100 * q ≤ worth a by omega)
            exact e3

theorem inv {risk a} (h : Reach risk a) : Inv a := by
  induction h with
  | begin => exact ⟨by decide, by decide, by simp [begin], by simp [begin], by simp [begin]⟩
  | step x _ hs ih => exact inv_step ih hs

/-! ### the promises -/

/-- 1. Never more than five coins. -/
theorem five_coins {risk a} (h : Reach risk a) : a.pos.length ≤ 5 := (inv h).len

/-- 2. The cash is exactly what the record says: the start, plus every closed trade, less what is still out.
    Nothing is lost on the way and no number is made up. -/
theorem books_balance {risk a} (h : Reach risk a) : (a.cash : Int) + nets a.pos = start + a.done := (inv h).sum

/-- 3. What an accepted buy looks like, on any account the rules can lead to. -/
theorem every_buy {risk a b liq half} (h : Reach risk a) (hs : step risk a (.buy liq half) = some b) :
    ∃ p hi, b.pos = p :: a.pos ∧ b.cash + paid p.s0 = a.cash      -- paid in full from the cash, never below zero
      ∧ p.s0 * 20 ≤ worth a                                       -- 5 % of the account at most
      ∧ p.s0 * 200 ≤ liq                                          -- 0.5 % of the pool at most
      ∧ least ≤ p.s0
      ∧ a.pos.length < 5
      ∧ hi * 9675 < worth a * 10000                               -- less than 3.25 % under the day's highest
      ∧ (∃ w, a.brk = some (w, hi) ∧ ¬ braked w hi                -- the brake was off at this minute's look …
          ∧ p.s0 * hi ≤ (30 * w - 29 * hi) * (worth a / 20)) := by  -- … and made the buy smaller by 30 × the fall
  have i := inv h
  simp only [step] at hs
  split at hs
  · cases hs
  · rename_i bw bhi hb
    split at hs
    · cases hs
    · rename_i hc
      split at hs
      · cases hs
      · rename_i h0
        simp only [Option.some.injEq] at hs; subst hs
        obtain ⟨b1, b2, b3, b4, b5⟩ := i.brk _ _ hb
        generalize hz : size risk (worth a) a.cash liq half bw bhi = s at h0 ⊢
        have hcap := size_cap hz h0 b1 (fun h => hc (Or.inl h))
        obtain ⟨c1, _, c2, c3, hpay⟩ := size_spec hz h0
        have e5 : maxPos = 5 := rfl
        have hn : a.n ≤ 4 := by omega
        have hm : a.n * bw ≤ 4 * bw := Nat.mul_le_mul_right _ hn
        have hbk : ¬ braked bw bhi := fun h => hc (Or.inl h)
        have hbk' := hbk
        unfold braked at hbk'
        exact ⟨_, bhi, rfl, by simp only; omega, hcap, c3, c1, by omega, by omega, bw, hb, hbk, c2⟩

/-- 4. A look 3 % or more under any worth of the last 24 hours stops every buy, until the next look. -/
theorem brake_stops {risk a b c t q liq half} (hq : q ∈ a.eq) (hd : q.1 + day > t) (hw : worth a * 100 ≤ q.2 * 97)
    (hl : step risk a (.look t) = some b) : step risk b (.buy liq half) ≠ some c := by
  simp only [step] at hl
  split at hl
  · cases hl
  · simp only [Option.some.injEq] at hl; subst hl
    have := high_mem t a.eq (worth a) q hq hd
    have hb : braked (worth a) (high a.eq t (worth a)) := by unfold braked; omega
    simp [step, hb]

/-- No buy at all without a look since the last price. -/
theorem look_first {risk a b f liq half} (hp : step risk a (.price f) = some b) : step risk b (.buy liq half) = none := by
  simp only [step, Option.some.injEq] at hp; subst hp; rfl

theorem nets_le {T : Nat} : ∀ (l : List Pos), (∀ p ∈ l, p.s0 * 20 ≤ T) → nets l * 2000 ≤ (l.length * (101 * T) : Nat)
  | [], _ => by simp [nets]
  | p :: l, h => by
    have h1 := h p List.mem_cons_self
    have h2 := nets_le l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [nets, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, net, paid] at h2 ⊢
    omega

/-- 5. The worst case. If every coin held went to zero at this moment, the cash left is the start plus the closed trades,
    less 25.25 % of the highest worth the account ever had. Nothing outside the open coins can be lost. -/
theorem worst_case {risk a} (h : Reach risk a) : (start + a.done - a.cash) * 10000 ≤ 2525 * (a.top : Int) := by
  have i := inv h
  have h1 := nets_le a.pos i.szs
  have h2 : a.pos.length * (101 * a.top) ≤ 5 * (101 * a.top) := Nat.mul_le_mul_right _ i.len
  have := i.sum
  omega

/-- 6. A coin sold exactly at the 14 % stop costs less than 1 % of the account it was bought with, both costs included. -/
theorem stop_costs {s v w : Nat} (hs : s * 20 ≤ w) (hv : s * 86 ≤ v * 100) : (paid s : Int) * 1000 - back v * 1000 ≤ 8 * w + 2000 := by
  unfold paid back; omega

end Daemok
