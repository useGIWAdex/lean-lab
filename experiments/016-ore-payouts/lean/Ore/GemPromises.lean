import Ore.GemProofs

/-!
## What we prove about the ORE that players mine

Each theorem starts where nothing is mined yet and holds after every list of events: any number of players, rounds and
calls, in any order and by anybody, whatever the random numbers are and however much a round mints.
-/
namespace Ore

/-- **The treasury always has enough.** The refined and unrefined ORE of all players, the motherlode, and what the rounds
still have to give are together never more than the ORE on its account. -/
theorem ore_always_covered (events : List Dig) :
    let s := digAll open_ events
    s.motherlode + (s.all.map s.refined).sum + (s.all.map s.unrefined).sum + s.toCome ≤ s.tokens := by
  intro s
  have S : Sound s := digAll_sound open_sound events
  have := refined_sum_le S
  have := S.cash
  rw [S.sumU]
  omega

/-- **The list of players is complete.** Whoever isn't on it has no ORE. -/
theorem nobody_is_left_out (events : List Dig) (player : Nat) :
    let s := digAll open_ events
    player ∉ s.all → s.refined player = 0 ∧ s.unrefined player = 0 := by
  intro s h
  have S : Sound s := digAll_sound open_sound events
  have h := S.stranger player h
  simp [Mine.refined, Mine.unrefined, Wallet.refresh, h]

/-- **A claim is paid in full.** Whenever a player comes, the treasury has all that they ask for, less the fee, and pays
exactly that. -/
theorem claim_is_paid (events : List Dig) (player bps : Nat) :
    let s := digAll open_ events
    let pay := (taken s player bps).1 + (taken s player bps).2 - feeOf s player bps
    Fits s player bps → pay ≤ s.tokens ∧ (claim s player bps).tokens = s.tokens - pay ∧
      (claim s player bps).refined player = s.refined player - (taken s player bps).1 +
        feeOf s player bps * unit / (s.totalUnrefined - (taken s player bps).2) *
          (s.unrefined player - (taken s player bps).2) / unit ∧
      (claim s player bps).unrefined player = s.unrefined player - (taken s player bps).2 := by
  intro s pay fits
  have S : Sound s := digAll_sound open_sound events
  have a := refined_le S player
  have b := unrefined_le S player
  have c : (taken s player bps).1 ≤ s.refined player := part_le _ _
  have d : (taken s player bps).2 ≤ s.unrefined player := part_le _ _
  have e := S.cash
  refine ⟨by omega, by rw [claim_eq fits], ?_, ?_⟩
  · rw [claim_eq fits]; simp only [Mine.refined, put_same, Wallet.refresh, Nat.add_sub_cancel_left]
  · rw [claim_eq fits]; simp only [Mine.unrefined, put_same]

/-- **The fee stays with the players.** What a claim takes out of the books is exactly what it pays: the fee moves from
unrefined to refined ORE, and none of it disappears or comes from nowhere. -/
theorem fee_stays (events : List Dig) (player bps : Nat) :
    let s := digAll open_ events
    let t := claim s player bps
    t.totalRefined + t.totalUnrefined + (s.tokens - t.tokens) = s.totalRefined + s.totalUnrefined := by
  intro s t
  by_cases fits : Fits s player bps
  · have S : Sound s := digAll_sound open_sound events
    have a := refined_le S player
    have b := unrefined_le S player
    have c : (taken s player bps).1 ≤ s.refined player := part_le _ _
    have d : (taken s player bps).2 ≤ s.unrefined player := part_le _ _
    have e := S.cash
    have f := feeOf_le s player bps
    change (claim s player bps).totalRefined + (claim s player bps).totalUnrefined +
      (s.tokens - (claim s player bps).tokens) = _
    rw [claim_eq fits]
    dsimp only
    omega
  · have : t = s := claim_refused fits
    rw [this]; omega

/-- **A tenth, rounded down, but at least one.** Only the last one to take out everything pays no fee, as nobody is left to
get it. -/
theorem fee_is_a_tenth (s : Mine) (player bps : Nat) (some : 0 < (taken s player bps).2)
    (others : (taken s player bps).2 < s.totalUnrefined) :
    feeOf s player bps = max 1 ((taken s player bps).2 / 10) :=
  ite_eq_left ⟨some, by omega⟩

/-- **Waiting never costs.** Nothing that anybody else does, and no time that passes, makes the ORE of a player less. Only
their own claim takes it out. -/
theorem waiting_never_costs (events : List Dig) (event : Dig) (player : Nat) (other : ∀ bps, event ≠ .claim player bps) :
    let s := digAll open_ events
    s.refined player ≤ (dig s event).refined player ∧ s.unrefined player ≤ (dig s event).unrefined player := by
  intro s
  have S : Sound s := digAll_sound open_sound events
  have same : ∀ {t : Mine}, t.wallet player = s.wallet player → s.factor ≤ t.factor →
      s.refined player ≤ t.refined player ∧ s.unrefined player ≤ t.unrefined player := fun {t} w f => by
    simp only [Mine.refined, Mine.unrefined, w, Wallet.refresh]
    refine ⟨Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ ?_)) _, Nat.le_refl _⟩
    omega
  have le := Nat.le_refl s.factor
  cases event with
  | play e =>
    cases e
    case checkpoint m k =>
      simp only [dig, collect]
      split
      · by_cases h : player = m
        · subst h; simp only [Mine.refined, Mine.unrefined, put_same, Wallet.refresh]
          exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        · exact same (put_other _ _ h) le
      · exact same rfl le
    all_goals exact same rfl le
  | claim m bps =>
    have h : player ≠ m := fun c => other bps (c ▸ rfl)
    change _ ≤ (claim s m bps).refined player ∧ _ ≤ (claim s m bps).unrefined player
    by_cases fits : Fits s m bps
    · rw [claim_eq fits]; exact same (put_other _ _ h) (Nat.le_add_right _ _)
    · rw [claim_refused fits]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ => exact same rfl le

/-- **A prize is never given out twice.** All players of a round together get at most what the round mints for its winner and
the motherlode, whoever collects first. -/
theorem prize_within_round (events : List Dig) (round winner : Nat)
    (drawn : ((digAll open_ events).game.rounds round).phase = .drawn winner) :
    let s := digAll open_ events
    ((s.game.who round).map fun m => gemOf (s.game.rounds round) (s.prize round) (s.before round m)
      (s.game.bets round m)).sum ≤ (s.prize round).reward + (s.prize round).motherlode := by
  intro s
  have S : Sound s := digAll_sound open_sound events
  have b := S.inv.board round (by rw [drawn]; exact Phase.noConfusion) winner
  simp only [gemOf, show (s.game.rounds round).phase = .drawn winner from drawn, b]
  exact prize_covers S round winner _

/-! ## A limit that we found -/

/-- **A claim of everything at once can be too big.** With 18,446.74407370956 ORE or more of one kind, the product in
`claim_ore` doesn't fit in 64 bits and the call fails. Nothing is lost: see the next theorem. -/
theorem too_much_at_once (s : Mine) (player : Nat)
    (much : 1844674407370956 ≤ s.unrefined player ∨ 1844674407370956 ≤ s.refined player) :
    claim s player whole = s :=
  claim_refused fun h => by
    have a := h.1; have b := h.2
    simp only [whole, Nat.min_self] at a b
    omega

/-- **A smaller part always works.** There are at most 5 million ORE, so a claim of up to 0.36 % goes through for everybody,
and a bigger one for everybody with less. -/
theorem a_part_works (s : Mine) (player bps : Nat) (small : bps ≤ 36)
    (a : s.refined player ≤ 5000000 * 10 ^ 11) (b : s.unrefined player ≤ 5000000 * 10 ^ 11) : Fits s player bps := by
  have h : min bps whole ≤ 36 := Nat.le_trans (Nat.min_le_left _ _) small
  have x := Nat.mul_le_mul a h
  have y := Nat.mul_le_mul b h
  exact ⟨by omega, by omega⟩

end Ore
