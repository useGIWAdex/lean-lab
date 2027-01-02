import Ore.Gems

/-! What stays true after every event on the ORE side. The sentences themselves are in `GemPromises.lean`. -/
namespace Ore

theorem unit_pos : 0 < unit := by decide

attribute [local irreducible] unit

/-- The exact part of a player in the refined ORE, in 2^48ths. -/
def Mine.exact (s : Mine) (m : Nat) : Nat :=
  (s.wallet m).refined * unit + (s.factor - (s.wallet m).factor) * (s.wallet m).unrefined

structure Sound (s : Mine) : Prop where
  inv : Inv s.game
  top : ∀ k m i, s.game.bets k m i ≠ 0 → s.before k m i + s.game.bets k m i ≤ onSquare (s.game.players k) i
  apart : ∀ k m n i, m ≠ n → s.game.bets k m i ≠ 0 → s.game.bets k n i ≠ 0 →
    s.before k m i + s.game.bets k m i ≤ s.before k n i ∨ s.before k n i + s.game.bets k n i ≤ s.before k m i
  once : s.all.Nodup
  stranger : ∀ m, m ∉ s.all → (s.wallet m).refined = 0 ∧ (s.wallet m).unrefined = 0
  older : ∀ m, (s.wallet m).factor ≤ s.factor
  sumU : (s.all.map s.unrefined).sum = s.totalUnrefined
  sumR : (s.all.map s.exact).sum ≤ s.totalRefined * unit
  cash : s.motherlode + s.totalRefined + s.totalUnrefined + s.toCome ≤ s.tokens

theorem open_sound : Sound open_ where
  inv := start_inv
  top := fun _ _ _ h => absurd rfl h
  apart := fun _ _ _ _ _ h => absurd rfl h
  once := List.nodup_nil
  stranger := fun _ _ => ⟨rfl, rfl⟩
  older := fun _ => Nat.le_refl _
  sumU := rfl
  sumR := Nat.zero_le _
  cash := by decide

/-! ## Rounds -/

theorem one_of {P : Nat → Bool} (r : Nat) : ∀ {l : List Nat}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬(P a = true ∧ P b = true)) → (l.map fun a => if P a = true then r else 0).sum ≤ r
  | [], _, _ => Nat.zero_le _
  | a :: l, nd, h => by
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases p : P a = true
    · have : (l.map fun a => if P a = true then r else 0) = l.map fun _ => 0 :=
        List.map_congr_left fun b hb => by
          have := h a (by simp) b (by simp [hb]) fun e => out (e ▸ hb)
          simp [show ¬P b = true from fun q => this ⟨p, q⟩]
      rw [this, sum_zero]; simp [p]
    · have := one_of r nd fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
      simpa [p] using this

/-- All parts of a prize together are at most the prize. -/
theorem prize_covers {s : Mine} (S : Sound s) (k w : Nat) (z : Prize) :
    ((s.game.who k).map fun m => oreOf z.split z.reward z.motherlode z.sample (onSquare (s.game.players k) w)
      (s.before k m w, s.game.bets k m w)).sum ≤ z.reward + z.motherlode := by
  have sum : onSquare (s.game.players k) w = ((s.game.who k).map fun m => s.game.bets k m w).sum := by
    simp only [onSquare, State.players, List.map_map, Function.comp_def]
  have shares : ∀ pot, ((s.game.who k).map fun m => share (s.game.bets k m w) pot
      (onSquare (s.game.players k) w)).sum ≤ pot := fun pot => by
    have := shares_le pot ((s.game.who k).map fun m => s.game.bets k m w)
    rw [← sum] at this
    simpa only [List.map_map, Function.comp_def] using this
  simp only [oreOf, sum_add]
  refine Nat.add_le_add ?_ (shares _)
  cases z.split
  · simp only [Bool.false_eq_true, ite_false]
    refine one_of z.reward (S.inv.once k) fun a _ b _ ne => ?_
    simp only [isTop, Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨p, q⟩
    have := S.apart k a b w ne (by omega) (by omega)
    omega
  · simpa only [ite_true] using shares z.reward

/-- A round gives no more than before if only its players have fewer parts left. -/
theorem uncollected_le {s t : Mine} {k : Nat}
    (gone : (s.game.rounds k).gone = true → (t.game.rounds k).gone = true) (who : t.game.who k = s.game.who k)
    (gem : ∀ m, t.gem k m ≤ s.gem k m) : t.uncollected k ≤ s.uncollected k := by
  unfold Mine.uncollected
  split
  · exact Nat.zero_le _
  · rename_i h
    rw [ite_eq_right (mt gone h), who]
    exact sum_le_sum _ fun m _ => gem m

theorem toCome_le {s t : Mine} (cur : t.game.current = s.game.current)
    (each : ∀ k, k < s.game.current → t.uncollected k ≤ s.uncollected k) : t.toCome ≤ s.toCome := by
  unfold Mine.toCome
  rw [cur]
  exact sum_le_sum _ fun k h => each k (List.mem_range.mp h)

theorem toCome_next {s t : Mine} (cur : t.game.current = s.game.current + 1)
    (each : ∀ k, k < s.game.current → t.uncollected k ≤ s.uncollected k) :
    t.toCome ≤ s.toCome + t.uncollected s.game.current := by
  unfold Mine.toCome
  rw [cur, List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact Nat.add_le_add_right (sum_le_sum _ fun k h => each k (List.mem_range.mp h)) _

/-- The gem of a round depends on the round's phase and squares only. -/
theorem gemOf_same {r r' : Round} (p : r'.phase = r.phase) (q : r'.sol = r.sol) (z : Prize) (b x : Player) :
    gemOf r' z b x = gemOf r z b x := by simp only [gemOf, p, q]

theorem gem_same {s t : Mine} {k m : Nat} (w : t.game.waits k m = s.game.waits k m)
    (p : (t.game.rounds k).phase = (s.game.rounds k).phase) (q : (t.game.rounds k).sol = (s.game.rounds k).sol)
    (z : t.prize k = s.prize k) (b : t.before k m = s.before k m) (x : t.game.bets k m = s.game.bets k m) :
    t.gem k m ≤ s.gem k m := by
  unfold Mine.gem
  rw [w, gemOf_same p q, z, b, x]
  exact Nat.le_refl _

/-- An event of the SOL side that leaves the notebook alone. -/
theorem quiet {s : Mine} (S : Sound s) {g : State} (I : Inv g) (who : g.who = s.game.who)
    (bets : g.bets = s.game.bets) (less : Mine.toCome { s with game := g } ≤ s.toCome) :
    Sound { s with game := g } where
  inv := I
  top := by simp only [State.players, who, bets]; exact S.top
  apart := by simp only [bets]; exact S.apart
  once := S.once
  stranger := S.stranger
  older := S.older
  sumU := S.sumU
  sumR := S.sumR
  cash := Nat.le_trans (Nat.add_le_add_left less _) S.cash

theorem wait_sound {s : Mine} (S : Sound s) (n : Nat) : Sound (dig s (.play (.wait n))) :=
  quiet S (wait_inv S.inv n) rfl rfl (Nat.le_refl _)

theorem gift_sound {s : Mine} (S : Sound s) (k a : Nat) : Sound (dig s (.play (.gift k a))) := by
  refine quiet S (gift_inv S.inv k a) rfl rfl (toCome_le rfl fun j _ => ?_)
  have same : ∀ {α : Type} (f : Round → α), (∀ r : Round, f { r with lamports := r.lamports + a } = f r) →
      f (put s.game.rounds k { s.game.rounds k with lamports := (s.game.rounds k).lamports + a } j) =
        f (s.game.rounds j) := fun f h => by
    by_cases e : j = k
    · subst e; rw [put_same]; exact h _
    · rw [put_other _ _ e]
  exact uncollected_le (fun h => (same Round.gone fun _ => rfl).trans h) rfl fun m =>
    gem_same rfl (same Round.phase fun _ => rfl) (same Round.sol fun _ => rfl) rfl rfl rfl

theorem close_sound {s : Mine} (S : Sound s) (k : Nat) : Sound (dig s (.play (.close k))) := by
  have I := close_inv S.inv k
  simp only [dig, step]
  unfold close at I ⊢
  dsimp only at I ⊢
  split at I
  · rename_i h
    rw [ite_eq_left h]
    refine quiet S I rfl rfl (toCome_le rfl fun j _ => ?_)
    by_cases e : j = k
    · subst e; simp [Mine.uncollected, put_same]
    · exact uncollected_le (by simp [put_other _ _ e]) rfl fun m =>
        gem_same rfl (by simp [put_other _ _ e]) (by simp [put_other _ _ e]) rfl rfl rfl
  · rename_i h
    rw [ite_eq_right h]; exact S

theorem refund_sound {s : Mine} (S : Sound s) : Sound (dig s (.play .refund)) := by
  refine quiet S (refund_inv S.inv) rfl rfl ?_
  refine Nat.le_trans (toCome_next rfl fun j h => ?_) (Nat.le_of_eq ?_)
  · have e := put_other s.game.rounds (a := s.game.current) { s.game.rounds s.game.current with
      phase := .refunded, sol := fun _ => 0,
      closesAt := max (s.game.rounds s.game.current).closesAt (s.game.slot + oneDay) } (Nat.ne_of_lt h)
    exact uncollected_le (fun g => (congrArg Round.gone e).trans g) rfl fun m =>
      gem_same rfl (congrArg Round.phase e) (congrArg Round.sol e) rfl rfl rfl
  · have : ∀ m, Mine.gem { s with game := step s.game .refund } s.game.current m = 0 := fun m => by
      simp only [Mine.gem, step, refund, put_same, gemOf, ite_self]
    simp only [Mine.uncollected, funext this, sum_zero, ite_self, Nat.add_zero]

theorem draw_sound {s : Mine} (S : Sound s) (w : Nat) (split hit : Bool) (random reward motherlode : Nat) :
    Sound (drawOre s w split hit random reward motherlode) := by
  have b := S.inv.board s.game.current (by rw [(S.inv.now _).mpr (Nat.le_refl _)]; exact Phase.noConfusion) w
  refine { S with inv := draw_inv S.inv w, top := S.top, apart := S.apart, sumU := S.sumU, sumR := S.sumR, cash := ?_ }
  have next := toCome_next (s := s) (t := drawOre s w split hit random reward motherlode) rfl fun j h =>
    uncollected_le (by simp [drawOre, draw, put_other _ _ (Nat.ne_of_lt h)]) rfl fun m =>
      gem_same rfl (by simp [drawOre, draw, put_other _ _ (Nat.ne_of_lt h)])
        (by simp [drawOre, draw, put_other _ _ (Nat.ne_of_lt h)])
        (by simp [drawOre, put_other _ _ (Nat.ne_of_lt h)]) rfl rfl
  have new : (drawOre s w split hit random reward motherlode).uncollected s.game.current ≤
      reward + if hit then s.motherlode else 0 := by
    unfold Mine.uncollected
    split
    · exact Nat.zero_le _
    · refine Nat.le_trans ?_ (prize_covers S s.game.current w
        { split, reward, motherlode := if hit then s.motherlode else 0, sample :=
          if (s.game.rounds s.game.current).sol w = 0 then 0 else random % (s.game.rounds s.game.current).sol w })
      refine sum_le_sum _ fun m _ => ?_
      simp only [Mine.gem, drawOre, draw, put_same, gemOf, b]
      exact if_le _ _
  have := S.cash
  change _ + _ ≤ s.tokens + (reward + motherlode)
  simp only [drawOre] at next new ⊢
  cases hit <;> simp only [Bool.false_eq_true, ite_true, ite_false] at next new ⊢ <;> omega

theorem deploy_sound {s : Mine} (S : Sound s) (m : Nat) (mask : Nat → Bool) (amount : Nat) :
    Sound (dig s (.play (.deploy m mask amount))) := by
  have I := deploy_inv S.inv m mask amount
  have cur := S.inv.current
  have playing : (s.game.rounds s.game.current).phase = .playing := (S.inv.now _).mpr (Nat.le_refl _)
  have board := fun i => S.inv.board s.game.current (by rw [playing]; exact Phase.noConfusion) i
  simp only [dig, base_eq S.inv m]
  generalize hB : put s.before s.game.current (put (s.before s.game.current) m fun i =>
    if s.game.bets s.game.current m i = 0 then (s.game.rounds s.game.current).sol i
    else s.before s.game.current m i) = B
  have Bsame : ∀ k x i, s.game.bets k x i ≠ 0 → B k x i = s.before k x i := fun k x i h => by
    rw [← hB]
    by_cases e : k = s.game.current
    · subst e; rw [put_same]
      by_cases f : x = m
      · subst f; rw [put_same, ite_eq_right h]
      · rw [put_other _ _ f]
    · rw [put_other _ _ e]
  have Bnew : ∀ i, s.game.bets s.game.current m i = 0 →
      B s.game.current m i = onSquare (s.game.players s.game.current) i := fun i h => by
    rw [← hB, put_same, put_same, ite_eq_left h, board]
  have Bold : ∀ k, k < s.game.current → B k = s.before k := fun k h => by
    rw [← hB, put_other _ _ (Nat.ne_of_lt h)]
  unfold deploy at I ⊢
  simp only [base_eq S.inv m] at I ⊢
  have still : Sound { s with before := B } :=
    { S with
      top := fun k x i h => by rw [show ({ s with before := B } : Mine).before = B from rfl, Bsame k x i h]; exact S.top k x i h
      apart := fun k x y i n h h' => by
        rw [show ({ s with before := B } : Mine).before = B from rfl, Bsame k x i h, Bsame k y i h']
        exact S.apart k x y i n h h'
      sumU := S.sumU
      sumR := S.sumR
      cash := Nat.le_trans (Nat.add_le_add_left (toCome_le (s := s) (t := { s with before := B }) rfl fun k h =>
        uncollected_le id rfl fun x => by simp [Mine.gem, Bold k h]) _) S.cash }
  split at I
  · rename_i h; rw [ite_eq_left h]; exact still
  rename_i h1
  split at I
  · rename_i h; rw [ite_eq_right h1, ite_eq_left h]; exact still
  rename_i h2
  rw [ite_eq_right h1, ite_eq_right h2]
  generalize hmore : added (s.game.bets s.game.current m) mask amount = more at I ⊢
  have fits : ∀ i, more i = 0 ∨ s.game.bets s.game.current m i = 0 := fun i => by
    rw [← hmore]; unfold added; split
    · rename_i h; exact .inr h.2.2
    · exact .inl rfl
  have b' := fun i => I.board s.game.current (by simp only [put_same, playing]; exact Phase.noConfusion) i
  simp only [put_same, board] at b'
  refine { S with inv := I, top := ?_, apart := ?_, sumU := S.sumU, sumR := S.sumR, cash := ?_ }
  · intro k x i; dsimp only
    by_cases e : k = s.game.current
    · subst e; intro h; refine Nat.le_trans ?_ (Nat.le_of_eq (b' i)); revert h; simp only [put_same]
      by_cases f : x = m
      · subst f; simp only [put_same]; intro h
        rcases Nat.eq_zero_or_pos (s.game.bets s.game.current x i) with z | z
        · rw [Bnew i z]; omega
        · have := (fits i).resolve_right (by omega)
          have t := S.top s.game.current x i (by omega)
          rw [Bsame s.game.current x i (by omega)]; omega
      · simp only [put_other _ _ f]; intro h
        have t := S.top _ x i h
        rw [Bsame _ x i h]; omega
    · simp only [State.players, put_other _ _ e]; intro h
      rw [Bsame k x i h]; exact S.top k x i h
  · have key : ∀ y i, y ≠ m → s.game.bets s.game.current y i ≠ 0 →
        s.game.bets s.game.current m i + more i ≠ 0 →
        B s.game.current m i + (s.game.bets s.game.current m i + more i) ≤ B s.game.current y i ∨
          B s.game.current y i + s.game.bets s.game.current y i ≤ B s.game.current m i := fun y i n h h' => by
      rw [Bsame _ y i h]
      rcases Nat.eq_zero_or_pos (s.game.bets s.game.current m i) with z | z
      · rw [Bnew i z]; exact .inr (S.top _ y i h)
      · have := (fits i).resolve_right (by omega)
        rw [Bsame s.game.current m i (by omega), this]
        exact S.apart s.game.current m y i (Ne.symm n) (by omega) h
    intro k x y i n; dsimp only
    by_cases e : k = s.game.current
    · subst e; simp only [put_same]
      by_cases f : x = m
      · subst f; simp only [put_same, put_other _ _ (Ne.symm n)]
        exact fun h h' => key y i (Ne.symm n) h' h
      · by_cases g : y = m
        · subst g; simp only [put_same, put_other _ _ f]
          exact fun h h' => (key x i f h h').symm
        · simp only [put_other _ _ f, put_other _ _ g]; intro h h'
          rw [Bsame _ x i h, Bsame _ y i h']; exact S.apart _ x y i n h h'
    · simp only [put_other _ _ e]; intro h h'
      rw [Bsame _ x i h, Bsame _ y i h']; exact S.apart _ x y i n h h'
  · refine Nat.le_trans (Nat.add_le_add_left (?_ : _ ≤ s.toCome) _) S.cash
    refine toCome_le (s := s) rfl fun k h => ?_
    have ne := Nat.ne_of_lt h
    refine uncollected_le (by simp [put_other _ _ ne]) (by simp [put_other _ _ ne]) fun x => ?_
    simp only [Mine.gem, put_other _ _ ne, Bold k h]
    by_cases f : x = m
    · subst f; simp [State.waits, put_same, Ne.symm ne]
    · simp [State.waits, put_other _ _ f]

/-! ## Players -/

/-- What `checkpoint` leaves alone, and that a player waits for fewer rounds afterwards. -/
theorem checkpoint_keeps (s : State) (m k : Nat) :
    (checkpoint s m k).who = s.who ∧ (checkpoint s m k).bets = s.bets ∧ (checkpoint s m k).current = s.current ∧
    (∀ j, ((checkpoint s m k).rounds j).phase = (s.rounds j).phase ∧ ((checkpoint s m k).rounds j).sol = (s.rounds j).sol ∧
      ((checkpoint s m k).rounds j).gone = (s.rounds j).gone) ∧
    (∀ j x, (checkpoint s m k).waits j x = true → s.waits j x = true) ∧
    (∀ j x, x ≠ m → (checkpoint s m k).waits j x = s.waits j x) := by
  have w : ∀ j x, State.waits { s with miners := put s.miners m { s.miners m with checkpoint := (s.miners m).round } } j x = true →
      s.waits j x = true := fun j x => by
    by_cases e : x = m
    · subst e; simp [State.waits, put_same]
    · simp [State.waits, put_other _ _ e]
  have w' : ∀ j x, x ≠ m → State.waits { s with miners := put s.miners m { s.miners m with checkpoint := (s.miners m).round } } j x =
      s.waits j x := fun j x e => by simp [State.waits, put_other _ _ e]
  unfold checkpoint
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ h => h, fun _ _ _ => rfl⟩
    | exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, w, w'⟩
    | refine ⟨rfl, rfl, rfl, fun j => ?_, w, w'⟩
      by_cases e : j = k
      · subst e; simp [put_same]
      · simp [put_other _ _ e]

theorem checkpoint_pays {s : State} {m k : Nat} (p : pays s m k) :
    s.waits k m = true ∧ (checkpoint s m k).waits k m = false := by
  obtain ⟨a, rfl, c, d, e⟩ := p
  refine ⟨by simp [State.waits, a], ?_⟩
  unfold checkpoint
  dsimp only
  rw [ite_eq_right a, ite_eq_right (fun h => h rfl), ite_eq_right (by simp [c]), ite_eq_right d, ite_eq_right (by omega)]
  simp [State.waits, put_same]

theorem checkpoint_toCome (s : Mine) (m k : Nat) :
    Mine.toCome { s with game := checkpoint s.game m k } ≤ s.toCome := by
  obtain ⟨who, bets, cur, rounds, waits, -⟩ := checkpoint_keeps s.game m k
  refine toCome_le cur fun j _ => uncollected_le (by simp [(rounds j).2.2]) (by simp [who]) fun x => ?_
  simp only [Mine.gem, bets, gemOf_same (rounds j).1 (rounds j).2.1]
  split
  · rename_i h; rw [ite_eq_left (waits j x h)]; exact Nat.le_refl _
  · exact Nat.zero_le _

/-- A payment of a round takes exactly the part of this player out of what is to come. -/
theorem checkpoint_takes {s : Mine} (S : Sound s) {m k : Nat} (p : pays s.game m k) :
    Mine.toCome { s with game := checkpoint s.game m k } +
      gemOf (s.game.rounds k) (s.prize k) (s.before k m) (s.game.miners m).sol ≤ s.toCome := by
  obtain ⟨who, bets, cur, rounds, waits, others⟩ := checkpoint_keeps s.game m k
  obtain ⟨was, now⟩ := checkpoint_pays p
  obtain ⟨-, here, open_, ne, -⟩ := p
  have past : k < s.game.current := by have := S.inv.seen m; omega
  have mem : m ∈ s.game.who k := by
    rw [here]; refine S.inv.member m fun z => ?_
    have := S.inv.behind m
    simp [State.waits] at was; omega
  have mine : (s.game.miners m).sol = s.game.bets k m := by rw [here]; exact S.inv.mine m
  have less : ∀ j, Mine.uncollected { s with game := checkpoint s.game m k } j ≤ s.uncollected j := fun j =>
    uncollected_le (by simp [(rounds j).2.2]) (by simp [who]) fun x => by
      simp only [Mine.gem, bets, gemOf_same (rounds j).1 (rounds j).2.1]
      split
      · rename_i h; rw [ite_eq_left (waits j x h)]; exact Nat.le_refl _
      · exact Nat.zero_le _
  have this_round : Mine.uncollected { s with game := checkpoint s.game m k } k +
      gemOf (s.game.rounds k) (s.prize k) (s.before k m) (s.game.miners m).sol = s.uncollected k := by
    have := sum_change (m := m) (f := Mine.gem { s with game := checkpoint s.game m k } k) (g := s.gem k)
      (fun x h => by simp only [Mine.gem, bets, gemOf_same (rounds k).1 (rounds k).2.1, others k x h])
      (S.inv.once k) mem
    rw [show Mine.gem { s with game := checkpoint s.game m k } k m = 0 by simp [Mine.gem, now],
      show s.gem k m = gemOf (s.game.rounds k) (s.prize k) (s.before k m) (s.game.bets k m) by simp [Mine.gem, was]] at this
    simp only [Mine.uncollected, (rounds k).2.2, open_, Bool.false_eq_true, ite_false, who, mine]
    omega
  unfold Mine.toCome
  dsimp only
  rw [cur]
  have a := sum_change (m := k)
    (f := fun j => if j = k then Mine.uncollected { s with game := checkpoint s.game m k } k else s.uncollected j)
    (g := s.uncollected) (fun x h => by simp [h]) List.nodup_range (List.mem_range.mpr past)
  simp only [ite_true] at a
  have b := sum_le_sum (f := Mine.uncollected { s with game := checkpoint s.game m k })
    (g := fun j => if j = k then Mine.uncollected { s with game := checkpoint s.game m k } k else s.uncollected j)
    (List.range s.game.current) fun j _ => by
      split
      · rename_i h; rw [h]; exact Nat.le_refl _
      · exact less j
  omega

/-- After `refresh` a player has at most their exact part. -/
theorem refresh_le (w : Wallet) (F : Nat) :
    (w.refresh F).refined * unit ≤ w.refined * unit + (F - w.factor) * w.unrefined := by
  simp only [Wallet.refresh, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _

theorem collect_sound {s : Mine} (S : Sound s) (m k : Nat) : Sound (collect s m k) := by
  have I := checkpoint_inv S.inv m k
  obtain ⟨who, bets, -⟩ := checkpoint_keeps s.game m k
  unfold collect
  split
  case isFalse => exact quiet S I who bets (checkpoint_toCome s m k)
  rename_i p
  have takes := checkpoint_takes S p
  generalize gemOf (s.game.rounds k) (s.prize k) (s.before k m) (s.game.miners m).sol = gem at takes ⊢
  have members : ∀ x, x ∈ (if m ∈ s.all then s.all else m :: s.all) ↔ x = m ∨ x ∈ s.all := fun x => by
    split
    · rename_i h; exact ⟨.inr, fun c => c.elim (· ▸ h) id⟩
    · exact List.mem_cons
  have step_ := refresh_le (s.wallet m) s.factor
  change _ ≤ s.exact m at step_
  dsimp only
  generalize hW : ({ (s.wallet m).refresh s.factor with
    unrefined := ((s.wallet m).refresh s.factor).unrefined + gem } : Wallet) = W
  have W1 : W.refined * unit ≤ s.exact m := by rw [← hW]; exact step_
  have W2 : W.unrefined = s.unrefined m + gem := by rw [← hW]; rfl
  have W3 : W.factor = s.factor := by rw [← hW]; rfl
  -- a sum over all players, when only player `m` changes
  have sums : ∀ f g : Nat → Nat, (∀ x, x ≠ m → f x = g x) → (m ∉ s.all → g m = 0) →
      ((if m ∈ s.all then s.all else m :: s.all).map f).sum + g m = (s.all.map g).sum + f m := fun f g same zero => by
    split
    · rename_i h; exact sum_change same S.once h
    · rename_i h; rw [List.map_cons, List.sum_cons, sum_same same h, zero h]; omega
  constructor <;> dsimp only
  case inv => exact I
  case top => simp only [State.players, who, bets]; exact S.top
  case apart => simp only [bets]; exact S.apart
  case once =>
    split
    · exact S.once
    · rename_i h; exact List.nodup_cons.mpr ⟨h, S.once⟩
  case stranger =>
    intro x h
    have h := mt (members x).mpr h
    rw [put_other _ _ fun c => h (.inl c)]
    exact S.stranger x fun c => h (.inr c)
  case older =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same, W3]; exact Nat.le_refl _
    · rw [put_other _ _ h]; exact S.older x
  case sumU =>
    have := sums (fun x => (put s.wallet m W x).unrefined) s.unrefined
      (fun x h => by simp only [Mine.unrefined, put_other _ _ h]) fun h => (S.stranger m h).2
    have u := S.sumU
    simp only [put_same, W2] at this
    change (List.map (fun x => (put s.wallet m W x).unrefined) _).sum = _
    omega
  case sumR =>
    have := sums (fun x => (put s.wallet m W x).refined * unit +
        (s.factor - (put s.wallet m W x).factor) * (put s.wallet m W x).unrefined) s.exact
      (fun x h => by simp only [Mine.exact, put_other _ _ h]) fun h => by simp [Mine.exact, S.stranger m h]
    simp only [put_same, W3, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at this
    have r := S.sumR
    change (List.map (fun x => (put s.wallet m W x).refined * unit +
        (s.factor - (put s.wallet m W x).factor) * (put s.wallet m W x).unrefined) _).sum ≤ _
    omega
  case cash =>
    have c := S.cash
    change s.motherlode + s.totalRefined + (s.totalUnrefined + gem) +
      Mine.toCome { s with game := checkpoint s.game m k } ≤ s.tokens
    omega

theorem sum_scaled {f g : Nat → Nat} {k total : Nat} (pos : 0 < k) (l : List Nat) (each : ∀ m, f m * k ≤ g m)
    (h : (l.map g).sum ≤ total * k) : (l.map f).sum ≤ total := by
  refine Nat.le_of_mul_le_mul_right ?_ pos
  rw [← sum_mul, List.map_map]
  exact Nat.le_trans (sum_le_sum _ fun m _ => each m) h

/-- The refined ORE of all players, each rounded down, is at most what the treasury has written down. -/
theorem refined_sum_le {s : Mine} (S : Sound s) : (s.all.map s.refined).sum ≤ s.totalRefined :=
  sum_scaled unit_pos s.all (fun m => refresh_le (s.wallet m) s.factor) S.sumR

theorem part_le (a bps : Nat) : a * min bps whole / whole ≤ a :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm whole]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _))

theorem refined_le {s : Mine} (S : Sound s) (m : Nat) : s.refined m ≤ s.totalRefined := by
  have pos := unit_pos
  by_cases h : m ∈ s.all
  · refine Nat.le_of_mul_le_mul_right ?_ pos
    exact Nat.le_trans (refresh_le _ _) (Nat.le_trans (le_sum_of_mem s.exact h) S.sumR)
  · simp [Mine.refined, Wallet.refresh, S.stranger m h]

theorem unrefined_le {s : Mine} (S : Sound s) (m : Nat) : s.unrefined m ≤ s.totalUnrefined := by
  by_cases h : m ∈ s.all
  · rw [← S.sumU]; exact le_sum_of_mem s.unrefined h
  · simp [Mine.unrefined, S.stranger m h]

/-- What a claim takes out, and the part of it that stays as a fee. -/
def taken (s : Mine) (m bps : Nat) : Nat × Nat :=
  (s.refined m * min bps whole / whole, s.unrefined m * min bps whole / whole)

def feeOf (s : Mine) (m bps : Nat) : Nat :=
  if 0 < (taken s m bps).2 ∧ 0 < s.totalUnrefined - (taken s m bps).2 then max 1 ((taken s m bps).2 / 10) else 0

/-- Both products fit in 64 bits. -/
def Fits (s : Mine) (m bps : Nat) : Prop :=
  s.refined m * min bps whole < 2 ^ 64 ∧ s.unrefined m * min bps whole < 2 ^ 64

theorem claim_eq {s : Mine} {m bps : Nat} (fits : Fits s m bps) :
    claim s m bps = { s with
      wallet := put s.wallet m { (s.wallet m).refresh s.factor with
        refined := s.refined m - (taken s m bps).1, unrefined := s.unrefined m - (taken s m bps).2 }
      totalRefined := s.totalRefined - (taken s m bps).1 + feeOf s m bps
      totalUnrefined := s.totalUnrefined - (taken s m bps).2
      factor := s.factor + feeOf s m bps * unit / (s.totalUnrefined - (taken s m bps).2)
      tokens := s.tokens - ((taken s m bps).1 + (taken s m bps).2 - feeOf s m bps) } := by
  unfold claim
  exact ite_eq_right (by have a := fits.1; have b := fits.2; simp only [Mine.refined, Mine.unrefined] at a b; simp only [Wallet.refresh] at a ⊢; omega)

theorem claim_refused {s : Mine} {m bps : Nat} (fits : ¬Fits s m bps) : claim s m bps = s :=
  ite_eq_left (by
    unfold Fits at fits; simp only [Mine.refined, Mine.unrefined] at fits; simp only [Wallet.refresh] at fits ⊢; omega)

theorem feeOf_le (s : Mine) (m bps : Nat) : feeOf s m bps ≤ (taken s m bps).2 := by
  unfold feeOf; split <;> omega

theorem claim_sound {s : Mine} (S : Sound s) (m bps : Nat) : Sound (claim s m bps) := by
  by_cases fits : Fits s m bps
  case neg =>
    rw [claim_refused fits]; exact S
  rw [claim_eq fits]
  have hr : (taken s m bps).1 ≤ s.refined m := part_le _ _
  have hu : (taken s m bps).2 ≤ s.unrefined m := part_le _ _
  have hR := refined_le S m
  have hU := unrefined_le S m
  have hf := feeOf_le s m bps
  have less : 0 < feeOf s m bps → 0 < s.totalUnrefined - (taken s m bps).2 := by
    unfold feeOf; split
    · rename_i h; exact fun _ => h.2
    · intro h; omega
  have zero : m ∉ s.all → s.refined m = 0 ∧ s.unrefined m = 0 := fun h => by
    simp [Mine.refined, Mine.unrefined, Wallet.refresh, S.stranger m h]
  generalize (taken s m bps).1 = r at *
  generalize (taken s m bps).2 = u at *
  generalize feeOf s m bps = fee at *
  generalize hd : fee * unit / (s.totalUnrefined - u) = d
  have dU : d * (s.totalUnrefined - u) ≤ fee * unit := by rw [← hd]; exact Nat.div_mul_le_self _ _
  generalize hW : ({ (s.wallet m).refresh s.factor with
    refined := s.refined m - r, unrefined := s.unrefined m - u } : Wallet) = W
  have W1 : W.refined = s.refined m - r := by rw [← hW]
  have W2 : W.unrefined = s.unrefined m - u := by rw [← hW]
  have W3 : W.factor = s.factor := by rw [← hW]; rfl
  have sumU : (s.all.map fun x => (put s.wallet m W x).unrefined).sum = s.totalUnrefined - u := by
    by_cases h : m ∈ s.all
    · have := sum_change (m := m) (f := fun x => (put s.wallet m W x).unrefined) (g := s.unrefined)
        (fun x h => by simp only [Mine.unrefined, put_other _ _ h]) S.once h
      simp only [put_same, W2, S.sumU] at this
      omega
    · rw [sum_same (m := m) (g := s.unrefined) (fun x h => by simp only [Mine.unrefined, put_other _ _ h]) h, S.sumU]
      have := (zero h).2; omega
  constructor <;> dsimp only
  case inv => exact S.inv
  case top => exact S.top
  case apart => exact S.apart
  case once => exact S.once
  case stranger =>
    intro x h; by_cases e : x = m
    · subst e; rw [put_same, W1, W2]; have := zero h; omega
    · rw [put_other _ _ e]; exact S.stranger x h
  case older =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same, W3]; omega
    · rw [put_other _ _ h]; have := S.older x; omega
  case sumU => exact sumU
  case sumR =>
    have split_ : ∀ x, x ≠ m → (put s.wallet m W x).refined * unit +
        (s.factor + d - (put s.wallet m W x).factor) * (put s.wallet m W x).unrefined =
        s.exact x + d * (put s.wallet m W x).unrefined := fun x h => by
      rw [put_other _ _ h, Mine.exact, Nat.add_comm s.factor d, Nat.add_sub_assoc (S.older x), Nat.add_mul]; omega
    have me : (put s.wallet m W m).refined * unit +
        (s.factor + d - (put s.wallet m W m).factor) * (put s.wallet m W m).unrefined + r * unit ≤
        s.exact m + d * (put s.wallet m W m).unrefined := by
      rw [put_same, W1, W3, Nat.add_sub_cancel_left, Nat.sub_mul]
      have := refresh_le (s.wallet m) s.factor
      have mono := Nat.mul_le_mul_right unit hr
      change s.refined m * unit ≤ s.exact m at this
      omega
    have total : (s.all.map fun x => s.exact x + d * (put s.wallet m W x).unrefined).sum ≤
        s.totalRefined * unit + fee * unit := by
      rw [sum_add]
      have : (s.all.map fun x => d * (put s.wallet m W x).unrefined).sum = d * (s.totalUnrefined - u) := by
        rw [← sumU]
        have := sum_mul d (s.all.map fun x => (put s.wallet m W x).unrefined)
        simp only [List.map_map, Function.comp_def] at this
        rw [Nat.mul_comm d, ← this]
        exact congrArg _ (List.map_congr_left fun x _ => Nat.mul_comm _ _)
      rw [this]
      exact Nat.add_le_add S.sumR dU
    have goal : (s.all.map fun x => (put s.wallet m W x).refined * unit +
        (s.factor + d - (put s.wallet m W x).factor) * (put s.wallet m W x).unrefined).sum + r * unit ≤
        s.totalRefined * unit + fee * unit := by
      by_cases h : m ∈ s.all
      · have := sum_change (m := m) split_ S.once h
        omega
      · rw [sum_same split_ h]
        have : r = 0 := by have := (zero h).1; omega
        rw [this]; omega
    change (s.all.map fun x => (put s.wallet m W x).refined * unit +
        (s.factor + d - (put s.wallet m W x).factor) * (put s.wallet m W x).unrefined).sum ≤ _
    have mono := Nat.mul_le_mul_right unit (Nat.le_trans hr hR)
    rw [Nat.add_mul, Nat.sub_mul]
    omega
  case cash =>
    have c := S.cash
    change s.motherlode + (s.totalRefined - r + fee) + (s.totalUnrefined - u) + s.toCome ≤ s.tokens - (r + u - fee)
    omega

theorem dig_sound {s : Mine} (S : Sound s) : ∀ e, Sound (dig s e)
  | .play (.wait n) => wait_sound S n
  | .play (.gift k a) => gift_sound S k a
  | .play (.deploy m mask a) => deploy_sound S m mask a
  | .play (.draw _) => S
  | .play .refund => refund_sound S
  | .play (.checkpoint m k) => collect_sound S m k
  | .play (.close k) => close_sound S k
  | .draw w split hit random reward motherlode => draw_sound S w split hit random reward motherlode
  | .claim m bps => claim_sound S m bps
  | .donate a => { S with
      sumU := S.sumU, sumR := S.sumR, top := S.top, apart := S.apart
      cash := Nat.le_trans S.cash (Nat.le_add_right _ _) }
  | .bury a => { S with
      sumU := S.sumU, sumR := S.sumR, top := S.top, apart := S.apart
      cash := by
        have := S.cash
        change s.motherlode + s.totalRefined + s.totalUnrefined + s.toCome ≤ s.tokens + a - a / 10 - (a - a / 10)
        omega }

theorem digAll_sound {s : Mine} (S : Sound s) : ∀ events, Sound (digAll s events)
  | [] => S
  | e :: es => digAll_sound (s := dig s e) (dig_sound S e) es

end Ore
