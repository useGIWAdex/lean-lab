import Ore.Flow

/-! What stays true after every event. The sentences themselves are in `FlowPromises.lean`. -/
namespace Ore

theorem put_same {α : Type} (f : Nat → α) (a : Nat) (b : α) : put f a b a = b := by simp [put]
theorem put_other {α : Type} (f : Nat → α) {a x : Nat} (b : α) (h : x ≠ a) : put f a b x = f x := by simp [put, h]

structure Inv (s : State) : Prop where
  slot : 1 ≤ s.slot
  current : 1 ≤ s.current
  seen : ∀ m, (s.miners m).round ≤ s.current
  behind : ∀ m, (s.miners m).checkpoint ≤ (s.miners m).round
  fresh : ∀ m, (s.miners m).checkpoint < s.current
  mine : ∀ m, (s.miners m).sol = s.bets (s.miners m).round m
  member : ∀ m, (s.miners m).round ≠ 0 → m ∈ s.who (s.miners m).round
  nobody : ∀ k m, m ∉ s.who k → s.bets k m = fun _ => 0
  once : ∀ k, (s.who k).Nodup
  joined : ∀ k m, m ∈ s.who k → k ≤ (s.miners m).round
  board : ∀ k, (s.rounds k).phase ≠ .refunded → ∀ i, (s.rounds k).sol i = onSquare (s.players k) i
  ok : ∀ k m i, s.bets k m i = 0 ∨ minDeposit ≤ s.bets k m i
  now : ∀ k, (s.rounds k).phase = .playing ↔ s.current ≤ k
  cash : ∀ k, s.current ≤ k → deposited (s.players k) ≤ (s.rounds k).lamports
  covered : ∀ k, (s.rounds k).gone = false → s.owed k ≤ (s.rounds k).lamports
  paid : ∀ k m, s.paid k m = [] ∨
    (s.paid k m = [(s.rounds k).owes (s.bets k m)] ∧ s.waits k m = false ∧ k < s.current ∧ m ∈ s.who k)
  shut : ∀ k, (s.rounds k).gone = true → k < s.current ∧ (s.rounds k).closesAt < s.slot

theorem start_inv : Inv start := by
  constructor
  case now => intro k; by_cases h : k = 0 <;> simp [start, h]; omega
  case shut => intro k; by_cases h : k = 0 <;> simp [start, h]
  case board => intro k; by_cases h : k = 0 <;> simp [start, h, onSquare, State.players]
  case cash => intro k _; exact Nat.le_trans (by decide : deposited [] ≤ 0) (Nat.zero_le _)
  all_goals simp [start, State.owed]

theorem players_ok {s : State} (I : Inv s) (k : Nat) : Allowed (s.players k) := by
  intro p hp i
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
  exact I.ok k m i

/-- What a round owes, in the words of `Rules.lean`. -/
theorem owes_drawn {s : State} (I : Inv s) {k w : Nat} (h : (s.rounds k).phase = .drawn w) (p : Player) :
    (s.rounds k).owes p = payout (s.players k) w p := by
  have b := I.board k (by rw [h]; exact Phase.noConfusion)
  simp only [Round.owes, h, payout, b]

theorem overBoard_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) : overBoard f = overBoard g := by
  rw [funext h]

theorem overBoard_add (f g : Nat → Nat) : (overBoard fun i => f i + g i) = overBoard f + overBoard g :=
  sum_add f g _

theorem deposited_eq (l : List Player) : deposited l = (l.map overBoard).sum := by
  unfold deposited overBoard onSquare
  exact (sum_swap (fun (p : Player) i => p i) (List.range squares) l).symm

/-- One entry of a sum changes. -/
theorem sum_change {f g : Nat → Nat} {m : Nat} (same : ∀ x, x ≠ m → f x = g x) : ∀ {l : List Nat}, l.Nodup → m ∈ l →
    (l.map f).sum + g m = (l.map g).sum + f m
  | a :: l, nd, h => by
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases e : a = m
    · subst e
      have : l.map f = l.map g := List.map_congr_left fun x hx => same x fun c => out (c ▸ hx)
      rw [this]; omega
    · have := sum_change same nd ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      rw [same a e]; omega

theorem sum_same {f g : Nat → Nat} {m : Nat} (same : ∀ x, x ≠ m → f x = g x) {l : List Nat} (h : m ∉ l) :
    l.map f = l.map g :=
  List.map_congr_left fun x hx => same x fun c => h (c ▸ hx)

theorem bets_zero {s : State} (I : Inv s) {k m : Nat} (h : (s.miners m).round < k) : s.bets k m = fun _ => 0 :=
  I.nobody k m fun c => by have := I.joined k m c; omega

theorem base_eq {s : State} (I : Inv s) (m : Nat) :
    (if (s.miners m).round = s.current then (s.miners m).sol else fun _ => 0) = s.bets s.current m := by
  split
  · rename_i h; rw [I.mine m, h]
  · rename_i h; exact (bets_zero I (by have := I.seen m; omega)).symm

theorem added_ok {base : Player} {mask : Nat → Bool} {amount : Nat}
    (big : ¬(amount < minDeposit ∧ (List.range squares).any mask = true)) (i : Nat)
    (ok : base i = 0 ∨ minDeposit ≤ base i) :
    base i + added base mask amount i = 0 ∨ minDeposit ≤ base i + added base mask amount i := by
  unfold added
  split
  · rename_i h
    refine .inr ?_
    have : (List.range squares).any mask = true := List.any_eq_true.mpr ⟨i, List.mem_range.mpr h.1, h.2.1⟩
    have : ¬amount < minDeposit := fun c => big ⟨c, this⟩
    omega
  · simpa using ok

/-- A sum over the players of a round when player `m` adds something. -/
theorem sum_deploy {s : State} (I : Inv s) (m : Nat) (more : Player) (F : Player → Nat) (zero : F (fun _ => 0) = 0) :
    (((if m ∈ s.who s.current then s.who s.current else m :: s.who s.current).map
      (put (s.bets s.current) m fun i => s.bets s.current m i + more i)).map F).sum + F (s.bets s.current m) =
    ((s.players s.current).map F).sum + F fun i => s.bets s.current m i + more i := by
  simp only [State.players, List.map_map]
  have same : ∀ x, x ≠ m → (F ∘ put (s.bets s.current) m fun i => s.bets s.current m i + more i) x =
      (F ∘ s.bets s.current) x := fun x h => by simp only [Function.comp, put_other _ _ h]
  have at_m : (F ∘ put (s.bets s.current) m fun i => s.bets s.current m i + more i) m =
      F fun i => s.bets s.current m i + more i := by simp only [Function.comp, put_same]
  split
  · rename_i h
    have := sum_change same (I.once _) h
    rw [at_m] at this
    exact this
  · rename_i h
    have none : F (s.bets s.current m) = 0 := by rw [I.nobody _ _ h, zero]
    rw [List.map_cons, List.sum_cons, at_m, sum_same same h]
    omega

theorem deploy_inv {s : State} (I : Inv s) (m : Nat) (mask : Nat → Bool) (amount : Nat) :
    Inv (deploy s m mask amount) := by
  unfold deploy
  simp only [base_eq I m]
  split
  · exact I
  rename_i big
  split
  · exact I
  rename_i due
  generalize hmore : added (s.bets s.current m) mask amount = more
  have cur := I.current
  have mok : ∀ i, s.bets s.current m i + more i = 0 ∨ minDeposit ≤ s.bets s.current m i + more i := fun i => by
    rw [← hmore]; exact added_ok big i (I.ok _ m i)
  have playing : (s.rounds s.current).phase = .playing := (I.now _).mpr (Nat.le_refl _)
  have members : ∀ x, x ∈ (if m ∈ s.who s.current then s.who s.current else m :: s.who s.current) ↔
      x = m ∨ x ∈ s.who s.current := fun x => by
    split
    · rename_i h; exact ⟨.inr, fun c => c.elim (· ▸ h) id⟩
    · exact List.mem_cons
  have chk : (s.miners m).checkpoint < s.current := I.fresh m
  have beh : (s.miners m).checkpoint ≤ s.current := Nat.le_of_lt chk
  constructor <;> dsimp only
  case slot => exact I.slot
  case current => exact cur
  case seen =>
    intro x; by_cases h : x = m
    · subst h; simp [put_same]
    · rw [put_other _ _ h]; exact I.seen x
  case behind =>
    intro x; by_cases h : x = m
    · subst h; simpa [put_same] using beh
    · rw [put_other _ _ h]; exact I.behind x
  case fresh =>
    intro x; by_cases h : x = m
    · subst h; simpa [put_same] using chk
    · rw [put_other _ _ h]; exact I.fresh x
  case mine =>
    intro x; by_cases h : x = m
    · subst h; simp [put_same]
    · rw [put_other _ _ h]
      by_cases e : (s.miners x).round = s.current
      · rw [e, put_same, put_other _ _ h, ← e]; exact I.mine x
      · rw [put_other _ _ e]; exact I.mine x
  case member =>
    intro x; by_cases h : x = m
    · subst h; intro _; simp only [put_same]; exact (members _).mpr (.inl rfl)
    · rw [put_other _ _ h]; intro z
      by_cases e : (s.miners x).round = s.current
      · rw [e, put_same]; exact (members _).mpr (.inr (e ▸ I.member x z))
      · rw [put_other _ _ e]; exact I.member x z
  case nobody =>
    intro k x; by_cases e : k = s.current
    · subst e; simp only [put_same]; intro h
      have h := mt (members x).mpr h
      rw [put_other _ _ fun c => h (.inl c)]
      exact I.nobody _ _ fun c => h (.inr c)
    · rw [put_other _ _ e, put_other _ _ e]; exact I.nobody k x
  case once =>
    intro k; by_cases e : k = s.current
    · subst e; simp only [put_same]
      split
      · exact I.once _
      · rename_i h; exact List.nodup_cons.mpr ⟨h, I.once _⟩
    · rw [put_other _ _ e]; exact I.once k
  case joined =>
    intro k x h
    have : k ≤ s.current ∧ (x ≠ m → k ≤ (s.miners x).round) := by
      by_cases e : k = s.current
      · subst e; rw [put_same] at h
        exact ⟨Nat.le_refl _, fun n => I.joined _ _ (((members x).mp h).resolve_left n)⟩
      · rw [put_other _ _ e] at h
        have := I.joined k x h; have := I.seen x
        exact ⟨by omega, fun _ => by omega⟩
    by_cases e : x = m
    · subst e; simpa [put_same] using this.1
    · rw [put_other _ _ e]; exact this.2 e
  case board =>
    intro k; by_cases e : k = s.current
    · subst e; simp only [put_same, State.players]; intro _ i
      have := sum_deploy I m more (fun p => p i) rfl
      have b := I.board s.current (by rw [playing]; exact Phase.noConfusion) i
      simp only [onSquare] at b this ⊢
      omega
    · simp only [State.players, put_other _ _ e]; exact I.board k
  case ok =>
    intro k x i; by_cases e : k = s.current
    · subst e; rw [put_same]
      by_cases h : x = m
      · subst h; rw [put_same]; exact mok i
      · rw [put_other _ _ h]; exact I.ok _ x i
    · rw [put_other _ _ e]; exact I.ok k x i
  case now =>
    intro k; by_cases e : k = s.current
    · subst e; simp [put_same, playing]
    · rw [put_other _ _ e]; exact I.now k
  case cash =>
    intro k h; by_cases e : k = s.current
    · subst e; simp only [put_same, State.players]
      have := sum_deploy I m more overBoard (sum_zero _)
      have c := I.cash _ h
      rw [deposited_eq] at c ⊢
      rw [overBoard_add] at this
      omega
    · simp only [State.players, put_other _ _ e]; exact I.cash k h
  case covered =>
    intro k; by_cases e : k = s.current
    · subst e; intro _
      simp only [State.owed, put_same, Round.owes, playing, ite_self, sum_zero, Nat.zero_le]
    · intro g
      rw [put_other _ _ e] at g
      have := I.covered k g
      simp only [State.owed, put_other _ _ e] at this ⊢
      refine Nat.le_trans (sum_le_sum _ fun x _ => ?_) this
      by_cases h : x = m
      · subst h; simp [State.waits, put_same, Ne.symm e]
      · simp [State.waits, put_other _ _ h]
  case paid =>
    intro k x
    rcases I.paid k x with h | ⟨h, w, lt, mem⟩
    · exact .inl h
    · refine .inr ?_
      have e : k ≠ s.current := by omega
      simp only [put_other _ _ e]
      refine ⟨h, ?_, lt, mem⟩
      by_cases h : x = m
      · subst h; simp [State.waits, put_same, Ne.symm e]
      · simpa [State.waits, put_other _ _ h] using w
  case shut =>
    intro k; by_cases e : k = s.current
    · subst e; simp only [put_same]; exact I.shut _
    · rw [put_other _ _ e]; exact I.shut k

theorem fees_eq {s : State} (I : Inv s) (w : Nat) :
    (s.rounds s.current).fees w = roundFees (s.players s.current) w := by
  have b := I.board s.current (by rw [(I.now _).mpr (Nat.le_refl _)]; exact Phase.noConfusion)
  simp only [Round.fees, roundFees, b]

theorem if_le (b : Bool) (n : Nat) : (if b = true then n else 0) ≤ n := by split <;> omega

/-- Both ways for a round to end. `r` is the account afterwards. -/
theorem end_inv {s : State} (I : Inv s) (r : Round) (phase : r.phase ≠ .playing)
    (board : r.phase ≠ .refunded → r.sol = (s.rounds s.current).sol)
    (gone : r.gone = (s.rounds s.current).gone)
    (covers : ((s.players s.current).map r.owes).sum ≤ r.lamports) :
    Inv { s with current := s.current + 1, rounds := put s.rounds s.current r } := by
  have cur := I.current
  have open_ : (s.rounds s.current).gone = false := by
    cases h : (s.rounds s.current).gone
    · rfl
    · have := (I.shut _ h).1; omega
  constructor <;> dsimp only
  case slot => exact I.slot
  case current => omega
  case seen => intro x; have := I.seen x; omega
  case behind => exact I.behind
  case fresh => intro x; have := I.fresh x; omega
  case mine => exact I.mine
  case member => exact I.member
  case nobody => exact I.nobody
  case once => exact I.once
  case joined => exact I.joined
  case ok => exact I.ok
  case board =>
    intro k; by_cases e : k = s.current
    · subst e; rw [put_same]; intro h i
      rw [board h]
      exact I.board s.current (by rw [(I.now _).mpr (Nat.le_refl _)]; exact Phase.noConfusion) i
    · rw [put_other _ _ e]; exact I.board k
  case now =>
    intro k; by_cases e : k = s.current
    · subst e; rw [put_same]; exact ⟨fun h => absurd h phase, fun h => by omega⟩
    · rw [put_other _ _ e, I.now k]; omega
  case cash =>
    intro k h; rw [put_other _ _ (by omega)]; exact I.cash k (by omega)
  case covered =>
    intro k; by_cases e : k = s.current
    · subst e; intro _
      simp only [State.owed, put_same]
      refine Nat.le_trans (sum_le_sum _ fun x _ => if_le _ _) ?_
      simpa only [State.players, List.map_map, Function.comp_def] using covers
    · simp only [State.owed, put_other _ _ e]; exact I.covered k
  case paid =>
    intro k x
    rcases I.paid k x with h | ⟨h, w, lt, mem⟩
    · exact .inl h
    · refine .inr ⟨?_, w, by omega, mem⟩
      rw [put_other _ _ (by omega)]; exact h
  case shut =>
    intro k; by_cases e : k = s.current
    · subst e; rw [put_same, gone, open_]; exact fun h => by simp at h
    · rw [put_other _ _ e]; intro h; have := I.shut k h; exact ⟨by omega, this.2⟩

theorem draw_inv {s : State} (I : Inv s) (w : Nat) : Inv (draw s w) := by
  refine end_inv I _ (by exact Phase.noConfusion) (fun _ => rfl) rfl ?_
  have b := I.board s.current (by rw [(I.now _).mpr (Nat.le_refl _)]; exact Phase.noConfusion)
  have all := payouts_within_deposits _ (players_ok I s.current) w
  have cash := I.cash _ (Nat.le_refl _)
  have : ∀ p, Round.owes { s.rounds s.current with
      phase := .drawn w, lamports := (s.rounds s.current).lamports - (s.rounds s.current).fees w,
      closesAt := max (s.rounds s.current).closesAt (s.slot + oneDay) } p = payout (s.players s.current) w p :=
    fun p => by simp only [Round.owes, payout, b]
  rw [funext this]
  simp only [fees_eq I w]
  change ((s.players s.current).map (payout (s.players s.current) w)).sum ≤ _
  omega

theorem refund_inv {s : State} (I : Inv s) : Inv (refund s) := by
  refine end_inv I _ (by exact Phase.noConfusion) (fun h => absurd rfl h) rfl ?_
  have cash := I.cash _ (Nat.le_refl _)
  rw [deposited_eq] at cash
  exact cash

/-- A player's account says that the round is done. -/
theorem done_inv {s : State} (I : Inv s) (m : Nat) (past : (s.miners m).round < s.current)
    (waits : (s.miners m).checkpoint ≠ (s.miners m).round) (pays : Bool)
    (enough : pays = true → (s.rounds (s.miners m).round).gone = false) :
    Inv { s with
      miners := put s.miners m { s.miners m with checkpoint := (s.miners m).round }
      rounds := if pays then put s.rounds (s.miners m).round { s.rounds (s.miners m).round with
        lamports := (s.rounds (s.miners m).round).lamports -
          (s.rounds (s.miners m).round).owes (s.miners m).sol } else s.rounds
      paid := if pays then put s.paid (s.miners m).round (put (s.paid (s.miners m).round) m
        ((s.rounds (s.miners m).round).owes (s.miners m).sol :: s.paid (s.miners m).round m)) else s.paid } := by
  generalize hk : (s.miners m).round = k at *
  have some : k ≠ 0 := by have := I.behind m; omega
  have mem : m ∈ s.who k := hk ▸ I.member m (by omega)
  have sol : (s.miners m).sol = s.bets k m := hk ▸ I.mine m
  rw [sol]
  generalize hR : (if pays then put s.rounds k { s.rounds k with
    lamports := (s.rounds k).lamports - (s.rounds k).owes (s.bets k m) } else s.rounds) = R
  have same : ∀ x, (R x).phase = (s.rounds x).phase ∧ (R x).sol = (s.rounds x).sol ∧
      (R x).gone = (s.rounds x).gone ∧ (R x).closesAt = (s.rounds x).closesAt ∧
      (x ≠ k → (R x).lamports = (s.rounds x).lamports) := fun x => by
    rw [← hR]; cases pays
    · simp
    · by_cases e : x = k
      · subst e; simp [put_same]
      · simp [put_other _ _ e]
  have owes : ∀ x, (R x).owes = (s.rounds x).owes := fun x => by
    funext p; simp only [Round.owes, (same x).1, (same x).2.1]
  have rest : ∀ j x, (x ≠ m ∨ j ≠ k) →
      State.waits { s with miners := put s.miners m { s.miners m with round := k, checkpoint := k } } j x =
        s.waits j x := fun j x h => by
    by_cases e : x = m
    · subst e
      have : k ≠ j := Ne.symm (h.resolve_left fun c => c rfl)
      simp [State.waits, put_same, hk, this]
    · simp [State.waits, put_other _ _ e]
  have mm : ({ s.miners m with checkpoint := k } : Miner) = { s.miners m with round := k, checkpoint := k } := by
    rw [← hk]
  rw [mm]
  constructor <;> dsimp only
  case slot => exact I.slot
  case current => exact I.current
  case seen =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same]; dsimp only; omega
    · rw [put_other _ _ h]; exact I.seen x
  case behind =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same]; exact Nat.le_refl _
    · rw [put_other _ _ h]; exact I.behind x
  case fresh =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same]; exact past
    · rw [put_other _ _ h]; exact I.fresh x
  case mine =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same]; exact sol
    · rw [put_other _ _ h]; exact I.mine x
  case member =>
    intro x; by_cases h : x = m
    · subst h; rw [put_same]; exact fun _ => mem
    · rw [put_other _ _ h]; exact I.member x
  case nobody => exact I.nobody
  case once => exact I.once
  case joined =>
    intro j x h; have := I.joined j x h
    by_cases e : x = m
    · subst e; rw [put_same]; dsimp only; omega
    · rw [put_other _ _ e]; exact this
  case ok => exact I.ok
  case board => intro j; rw [(same j).1, (same j).2.1]; exact I.board j
  case now => intro j; rw [(same j).1]; exact I.now j
  case cash => intro j h; rw [(same j).2.2.2.2 (by omega)]; exact I.cash j h
  case covered =>
    intro j g; rw [(same j).2.2.1] at g
    have c := I.covered j g
    by_cases e : j = k
    · subst e
      have now : State.waits { s with miners := put s.miners m { s.miners m with round := j, checkpoint := j } } j m =
          false := by simp [State.waits, put_same]
      have was : s.waits j m = true := by simp [State.waits, hk, waits]
      have := sum_change (m := m)
        (f := fun x => if State.waits { s with
          miners := put s.miners m { s.miners m with round := j, checkpoint := j } } j x = true
          then (s.rounds j).owes (s.bets j x) else 0)
        (g := fun x => if s.waits j x = true then (s.rounds j).owes (s.bets j x) else 0)
        (fun x h => by simp only [rest j x (.inl h)]) (I.once j) mem
      simp only [now, was, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at this
      have L : (s.rounds j).lamports - (s.rounds j).owes (s.bets j m) ≤ (R j).lamports := by
        rw [← hR]; cases pays <;> simp [put_same]
      simp only [State.owed, owes] at c ⊢
      exact Nat.le_trans (Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq this) c)) L
    · rw [(same j).2.2.2.2 e]
      refine Nat.le_trans (Nat.le_of_eq ?_) c
      simp only [State.owed, owes]
      refine congrArg _ (List.map_congr_left fun x _ => ?_)
      exact congrArg (fun b : Bool => if b = true then (s.rounds j).owes (s.bets j x) else 0) (rest j x (.inr e))
  case paid =>
    intro j x
    rw [owes]
    have old := I.paid j x
    have waited : ∀ {j x}, s.waits j x = false → State.waits { s with
        miners := put s.miners m { s.miners m with round := k, checkpoint := k } } j x = false := fun {j x} w => by
      by_cases h : x ≠ m ∨ j ≠ k
      · rw [rest j x h]; exact w
      · have : x = m ∧ j = k := by omega
        rw [this.1, this.2]; simp [State.waits, put_same]
    have keep : s.paid j x = [] ∨ (s.paid j x = [(s.rounds j).owes (s.bets j x)] ∧ State.waits { s with
        miners := put s.miners m { s.miners m with round := k, checkpoint := k } } j x = false ∧
        j < s.current ∧ x ∈ s.who j) := old.imp id fun ⟨a, b, c⟩ => ⟨a, waited b, c⟩
    cases pays
    · simpa [State.waits] using keep
    · by_cases h : x ≠ m ∨ j ≠ k
      · have : put s.paid k (put (s.paid k) m ((s.rounds k).owes (s.bets k m) :: s.paid k m)) j x = s.paid j x := by
          by_cases e : j = k
          · subst e; rw [put_same, put_other _ _ (h.resolve_right fun c => c rfl)]
          · rw [put_other _ _ e]
        simp only [ite_true, this]
        simpa [State.waits] using keep
      · have : x = m ∧ j = k := by omega
        obtain ⟨rfl, rfl⟩ := this
        have empty : s.paid j x = [] := old.resolve_right fun ⟨_, w, _⟩ => by simp [State.waits, hk, waits] at w
        simp only [ite_true, put_same, empty]
        exact .inr ⟨trivial, by simp [State.waits, put_same], past, mem⟩
  case shut => intro j; rw [(same j).2.2.1, (same j).2.2.2.1]; exact I.shut j

theorem checkpoint_inv {s : State} (I : Inv s) (m k : Nat) : Inv (checkpoint s m k) := by
  unfold checkpoint
  dsimp only
  split
  · exact I
  rename_i waits
  split
  · exact I
  rename_i e
  have e : k = (s.miners m).round := Classical.not_not.mp e
  subst e
  split
  · rename_i g
    simpa using done_inv I m (I.shut _ g).1 waits false (by simp)
  rename_i g
  split
  · exact I
  rename_i n
  have past : (s.miners m).round < s.current := by have := I.seen m; omega
  split
  · simpa using done_inv I m past waits false (by simp)
  · simpa using done_inv I m past waits true (by simpa using g)

theorem close_inv {s : State} (I : Inv s) (k : Nat) : Inv (close s k) := by
  unfold close
  dsimp only
  split
  · rename_i h
    have same : ∀ x, (put s.rounds k { s.rounds k with lamports := 0, gone := true } x).phase = (s.rounds x).phase ∧
        (put s.rounds k { s.rounds k with lamports := 0, gone := true } x).sol = (s.rounds x).sol ∧
        (put s.rounds k { s.rounds k with lamports := 0, gone := true } x).owes = (s.rounds x).owes := fun x => by
      by_cases e : x = k
      · subst e; rw [put_same]; exact ⟨rfl, rfl, rfl⟩
      · rw [put_other _ _ e]; exact ⟨rfl, rfl, rfl⟩
    refine { I with board := ?_, now := ?_, cash := ?_, covered := ?_, paid := ?_, shut := ?_ } <;> dsimp only
    · intro x; rw [(same x).1, (same x).2.1]; exact I.board x
    · intro x; rw [(same x).1]; exact I.now x
    · intro x c; rw [put_other _ _ (by omega)]; exact I.cash x c
    · intro x; by_cases e : x = k
      · subst e; rw [put_same]; intro c; simp at c
      · simp only [State.owed, put_other _ _ e]; exact I.covered x
    · intro x y; rw [(same x).2.2]; exact I.paid x y
    · intro x; by_cases e : x = k
      · subst e; rw [put_same]; exact fun _ => ⟨h.1, h.2.1⟩
      · rw [put_other _ _ e]; exact I.shut x
  · exact I

theorem gift_inv {s : State} (I : Inv s) (k a : Nat) : Inv (step s (.gift k a)) := by
  have same : ∀ x, ∃ b, put s.rounds k { s.rounds k with lamports := (s.rounds k).lamports + a } x =
      { s.rounds x with lamports := (s.rounds x).lamports + b } := fun x => by
    by_cases e : x = k
    · subst e; exact ⟨a, put_same _ _ _⟩
    · exact ⟨0, put_other _ _ e⟩
  refine { I with board := ?_, now := ?_, cash := ?_, covered := ?_, paid := ?_, shut := ?_ } <;> dsimp only [step] <;>
    intro x <;> obtain ⟨b, e⟩ := same x
  · rw [e]; exact I.board x
  · rw [e]; exact I.now x
  · rw [e]; exact fun c => Nat.le_trans (I.cash x c) (Nat.le_add_right _ _)
  · simp only [State.owed, e]; exact fun g => Nat.le_trans (I.covered x g) (Nat.le_add_right _ _)
  · rw [e]; exact I.paid x
  · rw [e]; exact I.shut x

theorem wait_inv {s : State} (I : Inv s) (n : Nat) : Inv (step s (.wait n)) :=
  { I with
    slot := Nat.le_trans I.slot (Nat.le_add_right _ _)
    shut := fun k g => ⟨(I.shut k g).1, Nat.lt_of_lt_of_le (I.shut k g).2 (Nat.le_add_right _ _)⟩ }

theorem step_inv {s : State} (I : Inv s) : ∀ e, Inv (step s e)
  | .wait n => wait_inv I n
  | .gift k a => gift_inv I k a
  | .deploy m mask a => deploy_inv I m mask a
  | .draw w => draw_inv I w
  | .refund => refund_inv I
  | .checkpoint m k => checkpoint_inv I m k
  | .close k => close_inv I k

theorem run_inv {s : State} (I : Inv s) : ∀ events, Inv (run s events)
  | [] => I
  | e :: es => run_inv (s := step s e) (step_inv I e) es

/-! ## The deadline of a round that has ended never moves -/

theorem closesAt_step (s : State) {k : Nat} (past : k < s.current) (e : Event) :
    k < (step s e).current ∧ ((step s e).rounds k).closesAt = (s.rounds k).closesAt := by
  have keep : ∀ j (r : Round), r.closesAt = (s.rounds j).closesAt →
      (put s.rounds j r k).closesAt = (s.rounds k).closesAt := fun j r h => by
    by_cases e : k = j
    · subst e; rw [put_same, h]
    · rw [put_other _ _ e]
  cases e <;> simp only [step, deploy, draw, refund, checkpoint, close]
  case wait => exact ⟨past, trivial⟩
  case gift => exact ⟨past, keep _ _ rfl⟩
  case draw => exact ⟨by omega, by rw [put_other _ _ (by omega)]⟩
  case refund => exact ⟨by omega, by rw [put_other _ _ (by omega)]⟩
  all_goals repeat' split
  all_goals first | exact ⟨past, trivial⟩ | exact ⟨past, rfl⟩ | exact ⟨past, keep _ _ rfl⟩

theorem closesAt_run {k : Nat} : ∀ (events : List Event) (s : State), k < s.current →
    ((run s events).rounds k).closesAt = (s.rounds k).closesAt
  | [], _, _ => rfl
  | e :: es, s, past => by
    have one := closesAt_step s past e
    exact (closesAt_run es (step s e) one.1).trans one.2

end Ore
