/-
  Round 3 of Daemok's trading crew (giwadex.com/daemok): one account in two parts, as a model of the code that runs there.
  Normal trades coins older than a day, Degen coins launched within a day. Money is whole micro-dollars.
  A price is whatever the market says: a held coin's value can become any number, zero included.
  The limits of rounds 1 and 2 are in `Daemok/Limits.lean`.
-/
namespace Daemok.Portfolio

set_option maxRecDepth 20000

abbrev start : Nat := 1000000000      -- $1,000
abbrev day   : Nat := 86400           -- seconds
abbrev cent  : Nat := 10000
abbrev least : Nat := 1000000         -- $1, the smallest buy

/-- `big` and `small` are the Normal part, `new` is the Degen part. -/
inductive Kind | big | small | new
  deriving Repr, DecidableEq

namespace Kind
def degen : Kind → Bool | big => false | small => false | new => true
/-- most of the account in one coin, % -/
def cap   : Kind → Nat | big => 5 | small => 3 | new => 1
/-- taken off each side of a trade, in thousandths -/
def cost  : Kind → Nat | big => 6 | small => 13 | new => 18
/-- sold this far under the entry, % -/
def stop  : Kind → Nat | big => 15 | small => 15 | new => 35
/-- a part is sold once, this far over the entry, % -/
def tp    : Kind → Nat | big => 15 | small => 50 | new => 100
/-- and this much of it, % -/
def tpf   : Kind → Nat | big => 60 | small => 50 | new => 50
/-- the stop and both costs, in thousandths -/
def risk  : Kind → Nat | big => 162 | small => 176 | new => 386
end Kind

/-- The share of the account that a part may hold, %. -/
def share : Bool → Nat | false => 90 | true => 10

structure Pos where
  m    : Nat            -- which coin
  k    : Kind
  s0   : Nat            -- the size bought
  sz   : Nat            -- what is left of it after the part sale
  v    : Nat            -- what the rest is worth now
  got  : Nat            -- what came back from the part sale
  half : Bool           -- a part was sold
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
  deriving Repr

def values (l : List Pos) : Nat := (l.map Pos.v).sum
def worth (a : Acct) : Nat := a.cash + values a.pos
/-- What the coins of one part are worth now. `true` is Degen. -/
def part (d : Bool) (l : List Pos) : Nat := (l.map fun p => if p.k.degen = d then p.v else 0).sum

/-- The highest worth of the last 24 hours, now included. -/
def high (eq : List (Nat × Nat)) (now w : Nat) : Nat :=
  eq.foldl (fun m q => if q.1 + day > now then max m q.2 else m) w

/-- 8 % or more under the day's highest. -/
def braked (w hi : Nat) : Prop := w * 100 ≤ hi * 92
instance (w hi : Nat) : Decidable (braked w hi) := inferInstanceAs (Decidable (_ ≤ _))

/-- The size of a buy. `w`: the account now, `hi`: the day's highest, `held`: what this part's coins are worth, `half`: the
coin passed the checks for half a size only. The first factor over `4 * hi` is the brake: 1 at the top, 0.1 just before −8 %. -/
def size (k : Kind) (w cash liq : Nat) (half : Bool) (hi held : Nat) : Nat :=
  let s := (45 * w - 41 * hi) * min (w * 10 / k.risk) (w * k.cap / 100) / (4 * hi)
  let s := if half then s / 2 else s
  let s := min (min s (w * share k.degen / 100 - held)) (min (liq / 200) (cash * 1000 / (1000 + k.cost)))
  let s := s / cent * cent
  if s < least then 0 else s

def back (k : Kind) (v : Nat) : Nat := v * (1000 - k.cost) / 1000
def paid (k : Kind) (s : Nat) : Nat := s * (1000 + k.cost) / 1000
/-- What is still out for a position: paid for it, less what the part sale brought back. -/
def net (p : Pos) : Int := (paid p.k p.s0 : Int) - p.got
def nets (l : List Pos) : Int := (l.map net).sum
/-- The money still out in one part. A coin that already paid for itself counts as zero and not as a gain. -/
def out (d : Bool) (l : List Pos) : Nat := (l.map fun p => if p.k.degen = d then (net p).toNat else 0).sum
/-- Above its stop line. -/
def above (p : Pos) : Prop := p.sz * (100 - p.k.stop) < p.v * 100
instance (p : Pos) : Decidable (above p) := inferInstanceAs (Decidable (_ < _))

inductive Act
  | price (f : Nat → Nat)            -- the market moves: the i-th coin held is worth f i
  | sell (i : Nat)                   -- at the stop, under the highest price, after its time: any sale is allowed here
  | half (i : Nat)                   -- the part sale
  | look (t : Nat)                   -- after the minute's sales: worth, the day's highest, the brake
  | buy (m : Nat) (k : Kind) (liq : Nat) (half : Bool)

def begin : Acct := ⟨start, [], [], 0, none, 0, start⟩

def step (a : Acct) : Act → Option Acct
  | .price f => some { a with pos := a.pos.mapIdx (fun i p => { p with v := f i }), brk := none }
  | .sell i =>
    match a.pos[i]? with
    | none => none
    | some p => some { a with cash := a.cash + back p.k p.v, pos := a.pos.eraseIdx i, brk := none,
                              done := a.done + (back p.k p.v : Int) - net p }
  | .half i =>
    match a.pos[i]? with
    | none => none
    | some p =>
      if p.half = true ∨ p.v * 100 < p.sz * (100 + p.k.tp) then none
      else some { a with cash := a.cash + back p.k (p.v * p.k.tpf / 100), brk := none,
                         pos := a.pos.set i { p with sz := p.sz - p.sz * p.k.tpf / 100, v := p.v - p.v * p.k.tpf / 100,
                                                     got := back p.k (p.v * p.k.tpf / 100), half := true } }
  | .look t =>
    -- the sales come first: no look while a coin is at its stop line or under it
    if t < a.now ∨ ¬ ∀ p ∈ a.pos, above p then none
    else some { a with now := t, eq := (t, worth a) :: a.eq, brk := some (worth a, high a.eq t (worth a)),
                       top := max a.top (worth a) }
  | .buy m k liq half =>
    match a.brk with
    | none => none
    | some (bw, bhi) =>
      if braked (worth a) bhi ∨ bw * share k.degen * 98 ≤ part k.degen a.pos * 10000 ∨ m ∈ a.pos.map Pos.m then none
      else
        let s := size k (worth a) a.cash liq half bhi (part k.degen a.pos)
        if s = 0 then none
        else some { a with cash := a.cash - paid k s, pos := ⟨m, k, s, s, s, 0, false⟩ :: a.pos }

/-- Every account the rules can lead to, whatever the market does. -/
inductive Reach : Acct → Prop
  | begin : Reach begin
  | step {a b : Acct} (x : Act) : Reach a → step a x = some b → Reach b

/-! ### the size -/

theorem size_spec {k w cash liq half hi held s} (h : size k w cash liq half hi held = s) (h0 : s ≠ 0) :
    least ≤ s ∧ (∃ q, s = cent * q) ∧ s * (4 * hi) ≤ (45 * w - 41 * hi) * (w * k.cap / 100) ∧ s * 200 ≤ liq
      ∧ paid k s ≤ cash ∧ held + s ≤ w * share k.degen / 100 := by
  unfold size at h
  simp only at h
  generalize hx : (45 * w - 41 * hi) * min (w * 10 / k.risk) (w * k.cap / 100) / (4 * hi) = x at h
  generalize hy : (if half = true then x / 2 else x) = y at h
  have hyx : y ≤ x := by subst hy; split <;> omega
  split at h
  · exact absurd h.symm h0
  · rename_i hl
    generalize hr : w * share k.degen / 100 = r at h hl ⊢
    generalize hc : cash * 1000 / (1000 + k.cost) = c at h hl
    generalize hq : min (min y (r - held)) (min (liq / 200) c) / cent = q at h hl
    have e : cent = 10000 := rfl
    have e1 : least = 1000000 := rfl
    rw [e] at h hl hq; rw [e1] at hl
    have hcs : s ≤ c := by omega
    have hp : paid k s ≤ cash := by
      unfold paid; subst hc; revert hcs; cases k <;> simp only [Kind.cost] <;> intro hcs <;> omega
    refine ⟨by omega, ⟨q, by rw [e]; omega⟩, ?_, by omega, hp, by omega⟩
    calc s * (4 * hi) ≤ x * (4 * hi) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (45 * w - 41 * hi) * min (w * 10 / k.risk) (w * k.cap / 100) := by rw [← hx]; exact Nat.div_mul_le_self _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)

theorem size_cap {k : Kind} {w hi s : Nat} (h : s * (4 * hi) ≤ (45 * w - 41 * hi) * (w * k.cap / 100)) (hb : w ≤ hi) (hr : ¬ braked w hi) :
    s * 100 ≤ w * k.cap := by
  have hp : 0 < hi := by unfold braked at hr; omega
  have h2 : s * (4 * hi) ≤ (w * k.cap / 100) * (4 * hi) := by
    rw [Nat.mul_comm (w * k.cap / 100)]; exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))
  have := Nat.le_of_mul_le_mul_right h2 (by omega)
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

theorem out_price (d : Bool) (f : Nat → Nat) : ∀ (l : List Pos), out d (l.mapIdx (fun i p => { p with v := f i })) = out d l := by
  intro l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have := ih (fun i => f (i+1))
    simp only [out, List.mapIdx_cons, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; rfl

theorem out_erase (d : Bool) : ∀ (l : List Pos) (i : Nat), out d (l.eraseIdx i) ≤ out d l
  | [], _ => by simp [out]
  | a :: l, 0 => by simp [out]
  | a :: l, i+1 => by
    have := out_erase d l i
    simp only [out, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega

theorem out_set (d : Bool) : ∀ (l : List Pos) (i : Nat) (p q : Pos), l[i]? = some p → q.k = p.k → net q ≤ net p →
    out d (l.set i q) ≤ out d l
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, 0, p, q, h, hk, hn => by
    simp at h; subst h
    simp only [out, List.set_cons_zero, List.map_cons, List.sum_cons, hk]
    split <;> omega
  | a :: l, i+1, p, q, h, hk, hn => by
    have := out_set d l i p q (by simpa using h) hk hn
    simp only [out, List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega

theorem ids_price (f : Nat → Nat) : ∀ (l : List Pos), (l.mapIdx (fun i p => { p with v := f i })).map Pos.m = l.map Pos.m := by
  intro l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have := ih (fun i => f (i+1))
    simp only [List.mapIdx_cons, List.map_cons] at this ⊢; rw [this]

theorem ids_set : ∀ (l : List Pos) (i : Nat) (p q : Pos), l[i]? = some p → q.m = p.m → (l.set i q).map Pos.m = l.map Pos.m
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, p, q, h, e => by simp at h; subst h; simp [e]
  | a :: l, i+1, p, q, h, e => by
    have := ids_set l i p q (by simpa using h) e
    simp at this ⊢; exact this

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

/-- One position: a whole number of cents was bought, the cap held, and no more is out than the rest cost. -/
structure Fine (top : Nat) (p : Pos) : Prop where
  cents : ∃ q, p.s0 = cent * q
  cap   : p.s0 * 100 ≤ top * p.k.cap
  first : p.half = false → p.got = 0 ∧ p.sz = p.s0
  rest  : net p * 1000 ≤ (p.sz * (1000 + p.k.cost) : Nat)

structure Inv (a : Acct) : Prop where
  sum  : (a.cash : Int) + nets a.pos = start + a.done
  ids  : (a.pos.map Pos.m).Nodup
  fine : ∀ p ∈ a.pos, Fine a.top p
  outs : out true a.pos * 65000 ≤ 10180 * a.top
  brk  : ∀ bw bhi, a.brk = some (bw, bhi) → bw ≤ bhi ∧ bw ≤ a.top ∧ worth a ≤ bw ∧ ∀ p ∈ a.pos, above p

/-- While every coin is above its stop, the money out in Degen is at most what its worth allows. -/
theorem out_le {T : Nat} : ∀ (l : List Pos), (∀ p ∈ l, Fine T p) → (∀ p ∈ l, above p) →
    out true l * 65000 ≤ part true l * 101800
  | [], _, _ => by simp [out]
  | p :: l, hf, ha => by
    have h1 := (hf p List.mem_cons_self).rest
    have h2 := ha p List.mem_cons_self
    have h3 := out_le l (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (fun q hq => ha q (List.mem_cons_of_mem _ hq))
    have h4 : (if p.k.degen = true then (net p).toNat else 0) * 65000 ≤ (if p.k.degen = true then p.v else 0) * 101800 := by
      cases hk : p.k <;> simp only [above, hk, Kind.stop, Kind.cost, Kind.degen] at h1 h2 ⊢
      · simp
      · simp
      · simp only [ite_true]
        have a1 : (net p).toNat * 1000 ≤ p.sz * 1018 := by omega
        have a2 : p.sz * 65 ≤ p.v * 100 := by omega
        calc (net p).toNat * 65000 = (net p).toNat * 1000 * 65 := by rw [Nat.mul_assoc]
          _ ≤ p.sz * 1018 * 65 := Nat.mul_le_mul_right _ a1
          _ = p.sz * 65 * 1018 := by rw [Nat.mul_assoc, Nat.mul_assoc]
          _ ≤ p.v * 100 * 1018 := Nat.mul_le_mul_right _ a2
          _ = p.v * 101800 := by rw [Nat.mul_assoc]
    simp only [out, part, List.map_cons, List.sum_cons] at h3 ⊢
    rw [Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add h4 h3

theorem half_rest {T p} (i : Fine T p) (hn : p.half = false) (hv : ¬ p.v * 100 < p.sz * (100 + p.k.tp)) :
    let q : Pos := { p with sz := p.sz - p.sz * p.k.tpf / 100, v := p.v - p.v * p.k.tpf / 100, got := back p.k (p.v * p.k.tpf / 100), half := true }
    net q ≤ net p ∧ net q * 1000 ≤ (q.sz * (1000 + q.k.cost) : Nat) := by
  obtain ⟨⟨c, hc⟩, _, hf, hr⟩ := i
  obtain ⟨g, hs⟩ := hf hn
  have e : cent = 10000 := rfl
  rw [e] at hc; rw [hs, hc] at hv; rw [hs, hc] at hr
  simp only [net, back, paid, g, hs, hc] at hr ⊢
  cases hk : p.k <;> simp only [hk, Kind.tp, Kind.tpf, Kind.cost] at hv hr ⊢ <;> omega

theorem Fine.mono {T U p} (i : Fine T p) (h : T ≤ U) : Fine U p :=
  ⟨i.cents, Nat.le_trans i.cap (Nat.mul_le_mul_right _ h), i.first, i.rest⟩

/-- Everything about an accepted buy in one place. -/
theorem buy_facts {a b m k liq half} (i : Inv a) (h : step a (.buy m k liq half) = some b) :
    ∃ s bw bhi, a.brk = some (bw, bhi) ∧ b = { a with cash := a.cash - paid k s, pos := ⟨m, k, s, s, s, 0, false⟩ :: a.pos }
      ∧ ¬ braked (worth a) bhi ∧ m ∉ a.pos.map Pos.m ∧ least ≤ s ∧ (∃ q, s = cent * q)
      ∧ s * (4 * bhi) ≤ (45 * worth a - 41 * bhi) * (worth a * k.cap / 100) ∧ s * 100 ≤ worth a * k.cap ∧ s * 200 ≤ liq
      ∧ paid k s ≤ a.cash ∧ part k.degen a.pos + s ≤ worth a * share k.degen / 100 := by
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
        simp only [Option.some.injEq] at h
        obtain ⟨b1, _, b3, _⟩ := i.brk _ _ hb
        generalize hs : size k (worth a) a.cash liq half bhi (part k.degen a.pos) = s at h0 h
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := size_spec hs h0
        have hr : ¬ braked (worth a) bhi := fun h => hc (Or.inl h)
        exact ⟨s, bw, bhi, hb, h.symm, hr, fun h => hc (Or.inr (Or.inr h)), c1, c2, c3,
          size_cap c3 (Nat.le_trans b3 b1) hr, c4, c5, c6⟩

theorem inv_step {a b x} (i : Inv a) (h : step a x = some b) : Inv b := by
  cases x with
  | price f =>
    simp only [step, Option.some.injEq] at h; subst h
    refine ⟨by simpa [nets_price] using i.sum, by simp only [ids_price]; exact i.ids, ?_, by simp only [out_price]; exact i.outs, by simp⟩
    intro p hp; obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.1 hp
    have g := i.fine (a.pos[n]) (List.getElem_mem hn)
    exact ⟨g.cents, g.cap, g.first, g.rest⟩
  | sell n =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i p hp
      simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, ?_, fun q hq => i.fine q (List.mem_of_mem_eraseIdx hq),
        Nat.le_trans (Nat.mul_le_mul_right _ (out_erase _ _ _)) i.outs, by simp⟩
      · have := nets_erase _ _ _ hp; have := i.sum; simp only; omega
      · exact i.ids.sublist ((List.eraseIdx_sublist _ _).map _)
  | half n =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i p hp
      split at h
      · cases h
      · rename_i hh
        simp only [Option.some.injEq] at h; subst h
        have g := i.fine p (List.mem_of_getElem? hp)
        have hf : p.half = false := by cases hq : p.half <;> simp_all
        have r := half_rest g hf (fun h => hh (Or.inr h))
        simp only at r
        refine ⟨?_, ?_, ?_, Nat.le_trans (Nat.mul_le_mul_right _ (out_set _ _ _ _ _ hp rfl r.1)) i.outs, by simp⟩
        · have g0 := (g.first hf).1
          have := i.sum
          simp only [nets_set _ _ _ _ hp, net]; omega
        · simp only; rw [ids_set _ _ p _ hp (by rfl)]; exact i.ids
        · intro q hq
          rcases List.mem_or_eq_of_mem_set hq with hq | rfl
          · exact i.fine q hq
          · exact ⟨g.cents, g.cap, by simp, r.2⟩
  | look t =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      have ha : ∀ p ∈ a.pos, above p := Decidable.byContradiction fun h => hc (Or.inr h)
      refine ⟨i.sum, i.ids, fun p hp => (i.fine p hp).mono (Nat.le_max_left _ _), ?_, ?_⟩
      · have := i.outs; simp only; omega
      · intro bw bhi e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨high_ge _ _ _, Nat.le_max_right _ _, Nat.le_refl _, ha⟩
  | buy m k liq half =>
    obtain ⟨s, bw, bhi, hb, rfl, _, hm, h1, ⟨q, hq⟩, _, hcap, _, hpay, hpart⟩ := buy_facts i h
    obtain ⟨b1, b2, b3, b4⟩ := i.brk _ _ hb
    have e : cent = 10000 := rfl
    have e1 : least = 1000000 := rfl
    rw [e] at hq; rw [e1] at h1
    have hp : paid k s = s + 10 * k.cost * q := by
      unfold paid; subst hq; cases k <;> simp only [Kind.cost] <;> omega
    have hw : worth { a with cash := a.cash - paid k s, pos := ⟨m, k, s, s, s, 0, false⟩ :: a.pos } ≤ worth a := by
      simp only [worth, values, List.map_cons, List.sum_cons]; omega
    have hf : Fine a.top ⟨m, k, s, s, s, 0, false⟩ := by
      refine ⟨⟨q, by rw [e]; exact hq⟩, Nat.le_trans hcap (Nat.mul_le_mul_right _ (by omega)), fun _ => ⟨rfl, rfl⟩, ?_⟩
      simp only [net, paid]; cases k <;> simp only [Kind.cost] <;> omega
    have ht : above ⟨m, k, s, s, s, 0, false⟩ := by
      simp only [above]; cases k <;> simp only [Kind.stop] <;> omega
    have hfs : ∀ p ∈ (⟨m, k, s, s, s, 0, false⟩ : Pos) :: a.pos, Fine a.top p := by
      intro p hp; rcases List.mem_cons.1 hp with rfl | hp
      · exact hf
      · exact i.fine p hp
    have hab : ∀ p ∈ (⟨m, k, s, s, s, 0, false⟩ : Pos) :: a.pos, above p := by
      intro p hp; rcases List.mem_cons.1 hp with rfl | hp
      · exact ht
      · exact b4 p hp
    refine ⟨?_, ?_, hfs, ?_, ?_⟩
    · have := i.sum
      simp only [nets, List.map_cons, List.sum_cons, net] at this ⊢; omega
    · simp only [List.map_cons, List.nodup_cons]; exact ⟨hm, i.ids⟩
    · by_cases hd : k.degen = true
      · have h5 := out_le _ hfs hab
        rw [hd] at hpart
        simp only [part, List.map_cons, List.sum_cons, hd, ite_true, share] at h5 hpart ⊢
        omega
      · have := i.outs
        simp only [out, List.map_cons, List.sum_cons, hd] at this ⊢
        simpa using this
    · intro x y e'
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨b1, b2, Nat.le_trans hw b3, hab⟩

theorem inv {a} (h : Reach a) : Inv a := by
  induction h with
  | begin => exact ⟨by decide, by decide, by simp [begin], by decide, by simp [begin]⟩
  | step x _ hs ih => exact inv_step ih hs

/-! ### the promises -/

/-- 1. No coin is held twice, so the limit for one buy is the limit for one coin. -/
theorem one_each {a} (h : Reach a) : (a.pos.map Pos.m).Nodup := (inv h).ids

/-- 2. The cash is exactly what the record says: the start, plus every closed trade, less what is still out. -/
theorem books_balance {a} (h : Reach a) : (a.cash : Int) + nets a.pos = start + a.done := (inv h).sum

/-- 3. What an accepted buy looks like, on any account the rules can lead to. -/
theorem every_buy {a b m k liq half} (h : Reach a) (hs : step a (.buy m k liq half) = some b) :
    ∃ p hi, b.pos = p :: a.pos ∧ p.k = k ∧ p.m = m ∧ b.cash + paid k p.s0 = a.cash   -- paid in full from the cash, never below zero
      ∧ p.s0 * 100 ≤ worth a * k.cap                              -- 5 %, 3 % or 1 % of the account at most
      ∧ p.s0 * 200 ≤ liq                                          -- 0.5 % of the pool at most
      ∧ least ≤ p.s0
      ∧ (∃ w, a.brk = some (w, hi) ∧ worth a ≤ w)                 -- hi: the day's highest, read at this minute's look
      ∧ worth a * 100 > hi * 92                                   -- right before the buy the account is less than 8 % under it
      ∧ p.s0 * (4 * hi) ≤ (45 * worth a - 41 * hi) * (worth a * k.cap / 100)   -- and the buy is smaller by 11.25 × the fall
      ∧ ∀ q ∈ b.pos, above q := by                                -- every coin held is above its stop line
  have i := inv h
  obtain ⟨s, bw, bhi, hb, rfl, hr, _, h1, _, h3, hcap, h4, hpay, _⟩ := buy_facts i hs
  have j := inv_step i hs
  unfold braked at hr
  exact ⟨_, bhi, rfl, rfl, rfl, by simp only; omega, hcap, h4, h1, ⟨bw, hb, (i.brk _ _ hb).2.2.1⟩, by omega, h3, (j.brk bw bhi hb).2.2.2⟩

/-- 4. Right after a buy its part is worth at most its share of the account: 90 % for Normal, 10 % for Degen.
    The account is measured just before the buy pays its cost. -/
theorem part_under_share {a b m k liq half} (h : Reach a) (hs : step a (.buy m k liq half) = some b) :
    part k.degen b.pos * 100 ≤ worth a * share k.degen := by
  obtain ⟨s, _, _, _, rfl, _, _, _, _, _, _, _, _, hp⟩ := buy_facts (inv h) hs
  simp only [part, List.map_cons, List.sum_cons, ite_true] at hp ⊢; omega

/-- 5. A look 8 % or more under any worth of the last 24 hours stops every buy, until the next look. -/
theorem brake_stops {a b c t q m k liq half} (hq : q ∈ a.eq) (hd : q.1 + day > t) (hw : worth a * 100 ≤ q.2 * 92)
    (hl : step a (.look t) = some b) : step b (.buy m k liq half) ≠ some c := by
  simp only [step] at hl
  split at hl
  · cases hl
  · simp only [Option.some.injEq] at hl; subst hl
    have := high_mem t a.eq (worth a) q hq hd
    have hb : braked (worth a) (high a.eq t (worth a)) := by unfold braked; omega
    have hb' : braked (worth { a with now := t, eq := (t, worth a) :: a.eq, brk := some (worth a, high a.eq t (worth a)), top := max a.top (worth a) }) (high a.eq t (worth a)) := hb
    simp [step, hb']

/-- 6. No buy at all without a look since the last price, and no look while a coin is at its stop line or under it. -/
theorem look_first {a b f m k liq half} (hp : step a (.price f) = some b) : step b (.buy m k liq half) = none := by
  simp only [step, Option.some.injEq] at hp; subst hp; rfl

theorem stops_first {a t p} (hp : p ∈ a.pos) (hs : p.v * 100 ≤ p.sz * (100 - p.k.stop)) : step a (.look t) = none := by
  simp only [step]; rw [ite_eq_left]
  exact Or.inr fun h => by have := h p hp; unfold above at this; omega

/-- 7. The worst case for Degen. If every new coin went to zero at this moment, the money lost on them is at most
    15.7 % of the highest worth the account ever had. It can be more than 10 %: when its coins fall, the part has room again. -/
theorem degen_worst {a} (h : Reach a) : out true a.pos * 1000 ≤ 157 * a.top := by
  have h1 := (inv h).outs
  have h2 : out true a.pos * 3250 ≤ 509 * a.top := by omega
  omega

/-- 8. A coin sold exactly at its stop line costs less than 1 % of the account it was bought with, both costs included:
    at most 0.81 % for a big coin, 0.53 % for a small one and 0.38 % for a new one. -/
theorem stop_costs {k : Kind} {s v w : Nat} (hs : s * 100 ≤ w * k.cap) (hv : s * (100 - k.stop) ≤ v * 100) :
    (paid k s : Int) * 10000 - back k v * 10000
      ≤ (match k with | .big => 81 | .small => 53 | .new => 38) * (w : Int) + 20000 := by
  unfold paid back
  cases k <;> simp only [Kind.cap, Kind.cost, Kind.stop] at hs hv ⊢
  · have b : s * 844 ≤ v * (1000 - 6) + 1 := by omega
    have c : (s * 1006 / 1000) * 1000 ≤ v * (1000 - 6) / 1000 * 1000 + s * 162 + 1000 := by omega
    omega
  · have b : s * 838 ≤ v * (1000 - 13) + 1 := by omega
    have c : (s * 1013 / 1000) * 1000 ≤ v * (1000 - 13) / 1000 * 1000 + s * 175 + 1000 := by omega
    omega
  · have b : s * 638 ≤ v * (1000 - 18) + 1 := by omega
    have c : (s * 1018 / 1000) * 1000 ≤ v * (1000 - 18) / 1000 * 1000 + s * 380 + 1000 := by omega
    omega

/-! ### what the limits don't give -/

def run (a : Acct) : List Act → Option Acct
  | [] => some a
  | x :: l => (step a x).bind (run · l)

theorem reach_run : ∀ (l : List Act) {a b : Acct}, Reach a → run a l = some b → Reach b
  | [], _, _, h, e => by simp [run] at e; subst e; exact h
  | x :: l, a, b, h, e => by
    simp only [run] at e
    cases hs : step a x with
    | none => simp [hs] at e
    | some c => rw [hs] at e; exact reach_run l (.step x h hs) e

/-- Nineteen large coins and eleven new ones, all bought in the first minute. -/
def full : List Act := .look 0 ::
  ((List.range 19).map fun i => .buy i .big 1000000000000 false) ++ ((List.range 11).map fun i => .buy (100 + i) .new 1000000000000 false)
def crash : List Act := [.price fun _ => 0]

/-- 9. There is no floor for the whole account. Both parts can be full at once. Here a crash of every coin then leaves
    less than a thousandth of one percent. The limits say how the money is spread, and not that it is safe. -/
theorem no_floor : ∃ a, Reach a ∧ worth a * 100000 < a.top := by
  have h : ((run begin (full ++ crash)).map fun a => decide (worth a * 100000 < a.top)) = some true := by decide +kernel
  cases e : run begin (full ++ crash) with
  | none => rw [e] at h; cases h
  | some a => rw [e] at h; exact ⟨a, reach_run _ .begin e, of_decide_eq_true (Option.some.inj h)⟩

end Daemok.Portfolio
