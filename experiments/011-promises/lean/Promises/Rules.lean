/-
  The rules of a launchpad where every creator picks the promises of a coin, in plain natural numbers, and what follows
  from them for every choice and every possible history of trades.

  The choices: how the coin grows, the fee (2 % at most), the dates at which the creator's own held coins come out, and
  one amount of SOL. They are part of the coin from its launch and nothing changes them.

  One coin, one account, three ways to grow:
    never  it stays on the curve of experiment 001 for good
    curve  it starts on that curve and becomes the pool of experiment 010 when the moment has come
    goal   everybody pays one fixed price and no fee until half of the coins are sold. Until then whoever brings coins back
           gets back exactly what they cost. Then the SOL and the other half are the pool
-/
namespace Promises.Rules

/-- All coins there will ever be, with 6 decimals: 1,000,000,000. -/
def SUPPLY : Nat := 1000000000000000
/-- The coins of the curve's formula that don't exist: 73,000,000. -/
def GAP : Nat := 73000000000000
/-- The formula starts with all coins and the 73,000,000 that don't exist. -/
def T0 : Nat := 1073000000000000

/-- Half of all coins: what a coin with a goal sells at one price, and what its pool starts with. -/
def HALF : Nat := 500000000000000

/-- The three ways to grow. -/
inductive Grows where
  | never
  | curve
  | goal
  deriving DecidableEq

/-- What a creator picks at the launch. -/
structure Choices where
  /-- the fee, in hundredths of a percent -/
  feeBps : Nat
  /-- how the coin grows -/
  graduates : Grows
  /-- when the creator's held coins begin to come out, and when all of them may be out (seconds since 1970) -/
  cliff : Nat
  stop : Nat
  /-- on a curve, the SOL that the formula starts with: a number and not money. With a goal, the SOL that has to come in. -/
  v0 : Nat

/-- What the program lets a creator pick: a fee of 2 % at most, dates in order, and 0.01 to 100 SOL. A goal must
divide half of the coins, so that the fixed price has no remainder. -/
structure Choices.Ok (k : Choices) : Prop where
  fee : k.feeBps ≤ 200
  dates : k.cliff ≤ k.stop
  v0Low : 10000000 ≤ k.v0
  v0High : k.v0 ≤ 100000000000
  even : k.graduates = .goal → HALF % k.v0 = 0

/-- With a goal: how many of the smallest units of the coin one lamport buys. -/
def Choices.rate (k : Choices) : Nat := HALF / k.v0

/-- The parts of the formula that are not money: on a curve `v0` and the 73,000,000 coins. In a pool, and with a goal from
the start, nothing is missing. -/
def gapSol (k : Choices) (pool : Bool) : Nat :=
  match pool, k.graduates with
  | true, _ => 0
  | false, .goal => 0
  | false, _ => k.v0
def gapTok : (way : Grows) → (pool : Bool) → Nat
  | _, true => 0
  | .goal, false => 0
  | _, false => GAP

/-- The curve of a coin that may graduate stops selling here, a little after the right moment (279,873,185 coins in the
formula). Without this stop somebody could buy nearly everything, graduate the coin into a pool with hardly any coins in
it, and sell back for the SOL of all the others. -/
def STOP : Nat := 279000000000000
/-- The fewest coins that the formula may have after a buy. A coin that never graduates may sell every coin there
is, and one with a goal sells half of them. -/
def minTok : (way : Grows) → (pool : Bool) → Nat
  | _, true => 0
  | .never, false => GAP
  | .curve, false => STOP
  | .goal, false => HALF

/-- The fee on the SOL side of a trade, in both stages. -/
def fee (bps sol : Nat) : Nat := sol * bps / 10000
/-- One fifth of the fee is for the platform, the rest for the coin's creator. -/
def padPart (f : Nat) : Nat := f / 5
def creatorPart (f : Nat) : Nat := f - padPart f

/-- Coins that a buyer gets for `sol` (after the fee). -/
def coinsFor (vSol vTok sol : Nat) : Nat := sol * vTok / (vSol + sol)
/-- SOL that `coins` are worth when they are sold (before the fee). -/
def solFor (vSol vTok coins : Nat) : Nat := coins * vSol / (vTok + coins)

structure State where
  /-- the creator's choices -/
  cfg : Choices
  /-- has the coin graduated? -/
  pool : Bool
  /-- the two numbers of the price formula -/
  vSol : Nat
  vTok : Nat
  /-- fees that wait for the creator and for the platform -/
  creatorFees : Nat
  padFees : Nat
  /-- coins that the creator bought and left in the vault, and how many of them have come out -/
  held : Nat
  taken : Nat
  /-- SOL in the account above the rent deposit, and coins in the vault -/
  sol : Nat
  vault : Nat

/-- A new coin: all coins in the vault, no SOL. -/
def start (k : Choices) : State := ⟨k, false, gapSol k false, SUPPLY + gapTok k.graduates false, 0, 0, 0, 0, 0, SUPPLY⟩

/-- The coin has a goal and has not reached its pool yet: one price for everybody, no fee, and the money back. -/
def State.early (s : State) : Prop := s.pool = false ∧ s.cfg.graduates = .goal
instance (s : State) : Decidable s.early := inferInstanceAs (Decidable (_ ∧ _))

/-- Coins in people's wallets. The creator's held coins are not among them. -/
def State.out (s : State) : Nat := SUPPLY - s.vault

/-- The right moment. On a curve: the pool's price would not be below the curve's. With a goal: half of the coins are sold,
which is exactly when the goal is paid in. -/
def Ready (s : State) : Prop :=
  s.pool = false ∧ ((s.cfg.graduates = .curve ∧ s.cfg.v0 * s.vTok < GAP * s.vSol) ∨ (s.cfg.graduates = .goal ∧ s.vTok = HALF))
instance (s : State) : Decidable (Ready s) := inferInstanceAs (Decidable (_ ∧ _))

/-- How many of the held coins may be out at the time `now`: none before the cliff, all of them from `stop` on, and the
share of the time that has passed in between. -/
def free (k : Choices) (held now : Nat) : Nat :=
  if now < k.cliff then 0 else if k.stop ≤ now then held else held * (now - k.cliff) / (k.stop - k.cliff)

inductive Op where
  | buy (lamports : Nat)
  | sell (coins : Nat)
  | claimCreator
  | claimPad
  | graduate
  /-- the creator buys and leaves the coins in the vault, at the time `now` -/
  | buyHeld (now lamports : Nat)
  /-- held coins come out to the creator, at the time `now` -/
  | release (now coins : Nat)
  /-- anybody may send SOL to the account or coins to the vault without the program -/
  | giftSol (lamports : Nat)
  | giftCoins (coins : Nat)

def net (bps sol : Nat) : Nat := sol - fee bps sol

/-- The fee that counts now: the one that was picked, and none before a goal is reached. -/
def bpsNow (s : State) : Nat := if s.early then 0 else s.cfg.feeBps
def buyCoins (s : State) (l : Nat) : Nat := if s.early then l * s.cfg.rate else coinsFor s.vSol s.vTok (net (bpsNow s) l)
/-- What `coins` are worth now, before the fee. -/
def worth (s : State) (c : Nat) : Nat := if s.early then c / s.cfg.rate else solFor s.vSol s.vTok c
/-- What a seller of `coins` gets. -/
def pays (s : State) (c : Nat) : Nat := net (bpsNow s) (worth s c)
/-- Before a goal is reached, coins come back only in whole lamports' worth. Otherwise a sale of one unit too much would
leave a number of coins that no buy can bring to exactly half, and nobody could ever reach the goal. -/
def Whole (s : State) (c : Nat) : Prop := s.early → c % s.cfg.rate = 0
instance (s : State) (c : Nat) : Decidable (Whole s c) := inferInstanceAs (Decidable (_ → _))

/-- What the program does with an instruction; `none` = refused, nothing changes. -/
def step (s : State) : Op → Option State
  | .buy l =>
    if 0 < buyCoins s l ∧ minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l then
      some { s with vSol := s.vSol + net (bpsNow s) l, vTok := s.vTok - buyCoins s l,
                    creatorFees := s.creatorFees + creatorPart (fee (bpsNow s) l),
                    padFees := s.padFees + padPart (fee (bpsNow s) l),
                    sol := s.sol + l, vault := s.vault - buyCoins s l }
    else none
  | .sell c =>
    if 0 < c ∧ Whole s c ∧ c ≤ s.out ∧ s.vTok + c ≤ SUPPLY + gapTok s.cfg.graduates s.pool ∧ pays s c ≤ s.sol then
      some { s with vSol := s.vSol - worth s c, vTok := s.vTok + c,
                    creatorFees := s.creatorFees + creatorPart (fee (bpsNow s) (worth s c)),
                    padFees := s.padFees + padPart (fee (bpsNow s) (worth s c)),
                    sol := s.sol - pays s c, vault := s.vault + c }
    else none
  | .claimCreator =>
    if s.creatorFees ≤ s.sol then some { s with creatorFees := 0, sol := s.sol - s.creatorFees } else none
  | .claimPad =>
    if s.padFees ≤ s.sol then some { s with padFees := 0, sol := s.sol - s.padFees } else none
  | .graduate =>
    if Ready s then some { s with pool := true, vSol := s.vSol - gapSol s.cfg false, vTok := s.vTok - gapTok s.cfg.graduates false } else none
  | .buyHeld now l =>
    if now < s.cfg.cliff ∧ 0 < buyCoins s l ∧ minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l then
      some { s with vSol := s.vSol + net (bpsNow s) l, vTok := s.vTok - buyCoins s l,
                    creatorFees := s.creatorFees + creatorPart (fee (bpsNow s) l),
                    padFees := s.padFees + padPart (fee (bpsNow s) l),
                    held := s.held + buyCoins s l, sol := s.sol + l }
    else none
  | .release now c =>
    if 0 < c ∧ s.taken + c ≤ free s.cfg s.held now then
      some { s with taken := s.taken + c, vault := s.vault - c }
    else none
  | .giftSol l => some { s with sol := s.sol + l }
  | .giftCoins c => if c ≤ s.out then some { s with vault := s.vault + c } else none

/-- Any number of instructions, in any order. -/
inductive Steps (s : State) : State → Prop
  | none : Steps s s
  | next {t u : State} (op : Op) : Steps s t → step t op = some u → Steps s u

/-- Every state that some history of instructions can lead to, for a coin with the choices `k`. -/
abbrev Reachable (k : Choices) (s : State) : Prop := Steps (start k) s

/-- What is always true, in both stages. -/
structure Good (s : State) : Prop where
  ok : s.cfg.Ok
  solPos : ¬ s.early → 0 < s.vSol
  tokPos : 0 < s.vTok
  vSolLow : gapSol s.cfg s.pool ≤ s.vSol
  vTokLow : minTok s.cfg.graduates s.pool ≤ s.vTok
  curve : gapSol s.cfg s.pool * (SUPPLY + gapTok s.cfg.graduates s.pool) ≤ s.vSol * s.vTok
  /-- the SOL covers the real part of the formula's side, and every fee -/
  covered : (s.vSol - gapSol s.cfg s.pool) + s.creatorFees + s.padFees ≤ s.sol
  /-- the real coins of the formula's side are in the vault, and the creator's held coins on top of them -/
  coins : s.vTok + (s.held - s.taken) ≤ s.vault + gapTok s.cfg.graduates s.pool
  /-- before a goal is reached: the SOL times the fixed price is exactly the coins that are sold, and there are no fees -/
  even : s.early → s.vSol * s.cfg.rate + s.vTok = SUPPLY ∧ s.creatorFees = 0 ∧ s.padFees = 0
  takenLow : s.taken ≤ s.held
  vaultMax : s.vault ≤ SUPPLY

theorem gapTok_le (g : Grows) (p : Bool) : gapTok g p ≤ GAP := by cases g <;> cases p <;> decide
theorem gap_le_min (g : Grows) (p : Bool) : gapTok g p ≤ minTok g p := by cases g <;> cases p <;> decide
theorem rate_goal {k : Choices} (ok : k.Ok) (w : k.graduates = .goal) : k.v0 * k.rate = HALF := by
  have := Nat.div_add_mod HALF k.v0
  have := ok.even w
  unfold Choices.rate
  omega
theorem rate_pos {k : Choices} (ok : k.Ok) (w : k.graduates = .goal) : 0 < k.rate :=
  Nat.pos_of_ne_zero fun z => by have := rate_goal ok w; rw [z, Nat.mul_zero] at this; exact absurd this (by decide)
theorem bpsNow_le {s : State} (ok : s.cfg.Ok) : bpsNow s ≤ 200 := by
  unfold bpsNow; split
  · omega
  · exact ok.fee
theorem Good.vTokHigh {s : State} (g : Good s) : s.vTok ≤ SUPPLY + gapTok s.cfg.graduates s.pool := by
  have := g.coins; have := g.vaultMax; omega

theorem fee_le {b : Nat} (hb : b ≤ 200) (x : Nat) : fee b x ≤ x := by
  unfold fee
  have := Nat.mul_le_mul_left x hb
  omega
theorem parts (f : Nat) : creatorPart f + padPart f = f := by
  unfold creatorPart padPart; have := Nat.div_le_self f 5; omega
theorem net_fee {b : Nat} (hb : b ≤ 200) (x : Nat) : net b x + fee b x = x := by unfold net; have := fee_le hb x; omega

/-- Never more than all held coins are free. -/
theorem free_le (k : Choices) (held now : Nat) : free k held now ≤ held := by
  unfold free
  split
  · omega
  · split
    · omega
    · rename_i a b
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (k.stop - k.cliff)]; exact Nat.mul_le_mul_left _ (by omega))

/-- Time only makes more coins free, never fewer. -/
theorem free_later {k : Choices} {held a b : Nat} (h : a ≤ b) : free k held a ≤ free k held b := by
  unfold free
  split
  · omega
  · rename_i h1
    rw [ite_eq_right (show ¬ b < k.cliff by omega)]
    split
    · rw [ite_eq_left (show k.stop ≤ b by omega)]; omega
    · rename_i h2
      split
      · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (k.stop - k.cliff)]; exact Nat.mul_le_mul_left _ (by omega))
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- Nor does buying more. -/
theorem free_more {k : Choices} {h h' now : Nat} (le : h ≤ h') : free k h now ≤ free k h' now := by
  unfold free
  split
  · omega
  · split
    · exact le
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ le)

theorem coinsFor_lt {v t x : Nat} (hv : 0 < v) (ht : 0 < t) : coinsFor v t x < t := by
  unfold coinsFor
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_comm t]; exact Nat.mul_lt_mul_of_pos_right (by omega) ht

/-- Buying does not lower `vSol * vTok`. -/
theorem buy_curve (v t x : Nat) : v * t ≤ (v + x) * (t - coinsFor v t x) := by
  unfold coinsFor
  have h : x * t / (v + x) * (v + x) ≤ x * t := Nat.div_mul_le_self ..
  rw [Nat.mul_sub_left_distrib, Nat.add_mul]
  rw [Nat.mul_comm (v + x) (x * t / (v + x))]; omega

/-- Selling does not lower `vSol * vTok`. -/
theorem sell_curve (v t c : Nat) : v * t ≤ (v - solFor v t c) * (t + c) := by
  unfold solFor
  have h : c * v / (t + c) * (t + c) ≤ c * v := Nat.div_mul_le_self ..
  rw [Nat.mul_sub_right_distrib, Nat.mul_add, Nat.mul_comm v c]; omega

/-- A sale of any size pays less than the formula's SOL. -/
theorem solFor_lt {v t c : Nat} (hv : 0 < v) (ht : 0 < t) : solFor v t c < v := by
  unfold solFor
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_comm v]; exact Nat.mul_lt_mul_of_pos_right (by omega) hv

theorem early_gaps {s : State} (e : s.early) : gapSol s.cfg s.pool = 0 ∧ gapTok s.cfg.graduates s.pool = 0 ∧
    minTok s.cfg.graduates s.pool = HALF := by
  obtain ⟨p, w⟩ := e
  unfold gapSol; rw [p, w]; exact ⟨rfl, rfl, rfl⟩

/-- What every accepted buy does to the formula. -/
theorem buy_facts {s : State} (g : Good s) {l : Nat} (_ : 0 < buyCoins s l) (h' : minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l) :
    buyCoins s l < s.vTok ∧
    gapSol s.cfg s.pool * (SUPPLY + gapTok s.cfg.graduates s.pool) ≤ (s.vSol + net (bpsNow s) l) * (s.vTok - buyCoins s l) ∧
    (¬ s.early → s.vSol * s.vTok ≤ (s.vSol + net (bpsNow s) l) * (s.vTok - buyCoins s l)) ∧
    (s.early → (s.vSol + net (bpsNow s) l) * s.cfg.rate + (s.vTok - buyCoins s l) = SUPPLY ∧ fee (bpsNow s) l = 0) := by
  by_cases e : s.early
  · obtain ⟨g1, g2, g3⟩ := early_gaps e
    have b : buyCoins s l = l * s.cfg.rate := ite_eq_left e
    have f : bpsNow s = 0 := ite_eq_left e
    have hH : HALF = 500000000000000 := rfl
    rw [g3] at h'
    have lt : buyCoins s l < s.vTok := by omega
    refine ⟨lt, by rw [g1, Nat.zero_mul]; exact Nat.zero_le _, fun n => absurd e n, fun _ => ?_⟩
    have z : fee (bpsNow s) l = 0 := by rw [f]; unfold fee; rw [Nat.mul_zero]
    have := (g.even e).1
    refine ⟨?_, z⟩
    unfold net
    rw [z, Nat.sub_zero, Nat.add_mul, ← b]
    omega
  · have b : buyCoins s l = coinsFor s.vSol s.vTok (net (bpsNow s) l) := ite_eq_right e
    have m := buy_curve s.vSol s.vTok (net (bpsNow s) l)
    rw [← b] at m
    exact ⟨by rw [b]; exact coinsFor_lt (g.solPos e) g.tokPos, Nat.le_trans g.curve m, fun _ => m, fun n => absurd n e⟩

/-- **The exit never closes.** On a curve a sale leaves at least the SOL that was never there: it takes only SOL that
buyers paid in. In the pool it takes less than all. Before a goal is reached it takes what those coins cost. -/
theorem sell_leaves {s : State} (g : Good s) {c : Nat} (h : s.vTok + c ≤ SUPPLY + gapTok s.cfg.graduates s.pool) :
    gapSol s.cfg s.pool + worth s c ≤ s.vSol ∧ (¬ s.early → worth s c < s.vSol) ∧
    (¬ s.early → s.vSol * s.vTok ≤ (s.vSol - worth s c) * (s.vTok + c)) := by
  by_cases e : s.early
  · obtain ⟨g1, g2, _⟩ := early_gaps e
    have w : worth s c = c / s.cfg.rate := ite_eq_left e
    refine ⟨?_, fun n => absurd e n, fun n => absurd e n⟩
    have := (g.even e).1
    rw [g1, w, Nat.zero_add]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)
  · have w : worth s c = solFor s.vSol s.vTok c := ite_eq_right e
    have lt := solFor_lt (c := c) (g.solPos e) g.tokPos
    have m := sell_curve s.vSol s.vTok c
    rw [w]
    refine ⟨?_, fun _ => lt, fun _ => m⟩
    have h1 := Nat.le_trans g.curve m
    have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (s.vSol - solFor s.vSol s.vTok c) h)
    have h3 : gapSol s.cfg s.pool ≤ s.vSol - solFor s.vSol s.vTok c :=
      Nat.le_of_mul_le_mul_right h2 (by have : 0 < SUPPLY := by decide
                                        omega)
    omega

theorem good_start {k : Choices} (ok : k.Ok) : Good (start k) := by
  have v := ok.v0Low
  have hg : ¬ k.graduates = .goal → gapSol k false = k.v0 := by
    intro n; unfold gapSol; cases h : k.graduates <;> first | rfl | exact absurd h n
  have hm : minTok k.graduates false ≤ SUPPLY + gapTok k.graduates false := by cases k.graduates <;> decide
  have hS : SUPPLY = 1000000000000000 := rfl
  constructor <;> simp only [start]
  · exact ok
  · intro n
    have : ¬ k.graduates = .goal := fun h => n ⟨rfl, h⟩
    rw [hg this]; omega
  · omega
  · exact Nat.le_refl _
  · exact hm
  · exact Nat.le_refl _
  · omega
  · omega
  · intro e
    have e' : k.graduates = .goal := e.2
    have : gapSol k false = 0 := by unfold gapSol; rw [e']
    rw [this, e']
    exact ⟨by simp only [gapTok]; omega, trivial, trivial⟩
  · omega
  · omega

/-- No instruction changes a choice. -/
theorem cfg_step {s t : State} {op : Op} (h : step s op = some t) : t.cfg = s.cfg := by
  cases op <;> simp only [step] at h <;> (try split at h) <;> cases h <;> rfl

theorem good_step {s t : State} {op : Op} (g : Good s) (h : step s op = some t) : Good t := by
  have g0 := g
  have room := gap_le_min s.cfg.graduates s.pool
  have hb := bpsNow_le g.ok
  obtain ⟨g0', g1, g2, g3, g4, g5, g6, g7, ge, g7', g8⟩ := g
  cases op with
  | buy l =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := hc
      injection h with h; subst h
      obtain ⟨hlt, hk, _, he⟩ := buy_facts g0 h1 h2
      have hp := parts (fee (bpsNow s) l)
      have hn := net_fee hb l
      constructor
      case ok => exact g0'
      case curve => exact hk
      case solPos => intro n; have := g1 n; dsimp only; omega
      case even => intro e; have a := he e; have b := ge e; exact ⟨a.1, by dsimp only; omega, by dsimp only; omega⟩
      all_goals dsimp only; omega
    · cases h
  | buyHeld now l =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨_, h1, h2⟩ := hc
      injection h with h; subst h
      obtain ⟨hlt, hk, _, he⟩ := buy_facts g0 h1 h2
      have hp := parts (fee (bpsNow s) l)
      have hn := net_fee hb l
      constructor
      case ok => exact g0'
      case curve => exact hk
      case solPos => intro n; have := g1 n; dsimp only; omega
      case even => intro e; have a := he e; have b := ge e; exact ⟨a.1, by dsimp only; omega, by dsimp only; omega⟩
      all_goals dsimp only; omega
    · cases h
  | release now c =>
    simp only [step] at h
    split at h
    · rename_i hc
      injection h with h; subst h
      have := free_le s.cfg s.held now
      constructor
      case ok => exact g0'
      case curve => exact g5
      case solPos => exact g1
      case even => exact ge
      all_goals dsimp only; omega
    · cases h
  | sell c =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨h0, hw, h1, h2, h3⟩ := hc
      injection h with h; subst h
      obtain ⟨hl, hl', hk⟩ := sell_leaves g0 h2
      have hp := parts (fee (bpsNow s) (worth s c))
      have hn := net_fee hb (worth s c)
      unfold State.out at h1
      unfold pays
      constructor
      case ok => exact g0'
      case solPos => intro n; have := hl' n; dsimp only; omega
      case curve =>
        by_cases e : s.early
        · show gapSol s.cfg s.pool * _ ≤ _
          rw [(early_gaps e).1, Nat.zero_mul]; exact Nat.zero_le _
        · exact Nat.le_trans g5 (hk e)
      case even =>
        intro e
        have e' : s.early := e
        have a := ge e'
        have f : bpsNow s = 0 := ite_eq_left e'
        have z : fee (bpsNow s) (worth s c) = 0 := by rw [f]; unfold fee; rw [Nat.mul_zero]
        have w : worth s c * s.cfg.rate = c := by
          rw [show worth s c = c / s.cfg.rate from ite_eq_left e']
          exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hw e'))
        refine ⟨?_, by dsimp only; omega, by dsimp only; omega⟩
        have le := Nat.mul_le_mul_right s.cfg.rate (show worth s c ≤ s.vSol by omega)
        dsimp only
        rw [Nat.sub_mul]
        omega
      all_goals dsimp only; omega
    · cases h
  | claimCreator =>
    simp only [step] at h
    split at h
    · injection h with h; subst h
      exact ⟨g0', g1, g2, g3, g4, g5, by dsimp only; omega, g7, fun e => ⟨(ge e).1, rfl, (ge e).2.2⟩, g7', g8⟩
    · cases h
  | claimPad =>
    simp only [step] at h
    split at h
    · injection h with h; subst h
      exact ⟨g0', g1, g2, g3, g4, g5, by dsimp only; omega, g7, fun e => ⟨(ge e).1, (ge e).2.1, rfl⟩, g7', g8⟩
    · cases h
  | graduate =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨p, way⟩ := hc
      injection h with h; subst h
      have hG : GAP = 73000000000000 := rfl
      have hP : STOP = 279000000000000 := rfl
      have hH : HALF = 500000000000000 := rfl
      have v := g0'.v0Low
      rw [p] at g3 g4 g5 g6 g7
      have hi : gapSol s.cfg false < s.vSol ∧ gapTok s.cfg.graduates false < s.vTok := by
        rcases way with ⟨w, price⟩ | ⟨w, half⟩
        · rw [w] at g4
          have e : gapSol s.cfg false = s.cfg.v0 := by unfold gapSol; rw [w]
          rw [w, e]
          simp only [minTok, gapTok] at g4 ⊢
          have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left s.cfg.v0 (show GAP ≤ s.vTok by omega)) price
          rw [Nat.mul_comm] at this
          exact ⟨Nat.lt_of_mul_lt_mul_left this, by omega⟩
        · have a := (ge ⟨p, w⟩).1
          have e : gapSol s.cfg false = 0 := by unfold gapSol; rw [w]
          rw [e, w, half]
          refine ⟨Nat.pos_of_ne_zero fun z => ?_, by decide⟩
          rw [z, half, Nat.zero_mul] at a
          exact absurd a (by decide)
      constructor
      case ok => exact g0'
      case solPos => intro _; dsimp only; omega
      case even => intro e; exact absurd e.1 (by simp)
      case tokPos => dsimp only; omega
      case vSolLow => exact Nat.zero_le _
      case vTokLow => exact Nat.zero_le _
      case curve => show 0 * _ ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
      case covered => exact g6
      case coins => show s.vTok - gapTok s.cfg.graduates false + (s.held - s.taken) ≤ s.vault + 0; omega
      all_goals dsimp only; omega
    · cases h
  | giftSol l =>
    simp only [step] at h
    injection h with h; subst h; exact ⟨g0', g1, g2, g3, g4, g5, by dsimp only; omega, g7, ge, g7', g8⟩
  | giftCoins c =>
    simp only [step] at h
    split at h
    · rename_i hc; unfold State.out at hc; injection h with h; subst h
      exact ⟨g0', g1, g2, g3, g4, g5, g6, by dsimp only; omega, ge, g7', by dsimp only; omega⟩
    · cases h

theorem good_steps {s t : State} (g : Good s) (h : Steps s t) : Good t := by
  induction h with
  | none => exact g
  | next _ _ e ih => exact good_step ih e

theorem good {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) : Good s := good_steps (good_start ok) r

/-! ## What we promise, whatever the creator picked -/

/-- **1. The choices are for good.** No history of instructions changes any of them. -/
theorem choices_stay {k : Choices} {s : State} (r : Reachable k s) : s.cfg = k := by
  induction r with
  | none => rfl
  | next _ _ e ih => exact (cfg_step e).trans ih

/-- **2. Fixed supply.** The coins in the vault and in people's wallets are exactly 1,000,000,000. -/
theorem supply_fixed {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) : s.vault + s.out = SUPPLY := by
  have := (good ok r).vaultMax; unfold State.out; omega

/-- **3. Everybody can always sell.** After any history, any holder can sell any amount that is in people's wallets, all of
it at once included: the program does not refuse, and it has the SOL. (Before a goal is reached the amount is in whole
lamports' worth, see `Whole`. Every buy brings such an amount, and `never` and `curve` ask nothing.) -/
theorem can_always_sell {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) {c : Nat} (h0 : 0 < c) (hw : Whole s c) (h : c ≤ s.out) :
    ∃ t, step s (.sell c) = some t ∧ s.sol = t.sol + pays s c := by
  have g := good ok r
  have g5 := g.covered; have g6 := g.coins; have g7 := g.vaultMax
  have hT : s.vTok + c ≤ SUPPLY + gapTok s.cfg.graduates s.pool := by unfold State.out at h; omega
  have hl := (sell_leaves g hT).1
  have hn := net_fee (bpsNow_le g.ok) (worth s c)
  have hs : pays s c ≤ s.sol := by unfold pays; omega
  refine ⟨_, by simp only [step]; exact ite_eq_left ⟨h0, hw, h, hT, hs⟩, ?_⟩
  dsimp only; omega

/-- **4. Nobody can take the money out.** An instruction that lowers the coin's SOL is a sale, which pays the formula's
price for the coins that came back, or a payout of fees already earned. Graduation and the creator's held coins are not
among them. -/
theorem only_sales_and_fees {s t : State} {op : Op} (h : step s op = some t) (less : t.sol < s.sol) :
    (∃ c, op = .sell c ∧ t.vault = s.vault + c ∧ s.sol = t.sol + pays s c) ∨
    (op = .claimCreator ∧ s.sol = t.sol + s.creatorFees) ∨
    (op = .claimPad ∧ s.sol = t.sol + s.padFees) := by
  cases op <;> simp only [step] at h <;> (try split at h) <;> (try cases h) <;> simp only at less ⊢
  case sell.isTrue c hc => left; exact ⟨c, rfl, rfl, by omega⟩
  case claimCreator.isTrue => right; left; exact ⟨trivial, by omega⟩
  case claimPad.isTrue => right; right; exact ⟨trivial, by omega⟩
  all_goals omega

/-- The fees are covered on top of the real SOL of the formula: paying them never touches the holders' SOL. -/
theorem fees_are_extra {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) :
    (s.vSol - gapSol s.cfg s.pool) + s.creatorFees + s.padFees ≤ s.sol := (good ok r).covered

/-- **5. The fee is the one that was picked.** A buy adds exactly that share of the SOL to the unpaid fees, a fifth of it
for the platform and the rest for the creator. Before a goal is reached there is no fee at all. -/
theorem buy_split {k : Choices} {s t : State} {l : Nat} (r : Reachable k s) (h : step s (.buy l) = some t) :
    (¬ s.early → t.padFees = s.padFees + l * k.feeBps / 10000 / 5 ∧
      t.creatorFees = s.creatorFees + (l * k.feeBps / 10000 - l * k.feeBps / 10000 / 5)) ∧
    (s.early → t.padFees = s.padFees ∧ t.creatorFees = s.creatorFees ∧ t.vSol = s.vSol + l) := by
  rw [← choices_stay r]
  simp only [step] at h
  split at h <;> cases h
  constructor <;> intro e
  · rw [show bpsNow s = s.cfg.feeBps from ite_eq_right e]; exact ⟨rfl, rfl⟩
  · rw [show bpsNow s = 0 from ite_eq_left e]; simp [net, fee, creatorPart, padPart]

/-- The same for a sale. -/
theorem sell_split {k : Choices} {s t : State} {c : Nat} (r : Reachable k s) (h : step s (.sell c) = some t) :
    (¬ s.early → t.padFees = s.padFees + worth s c * k.feeBps / 10000 / 5 ∧
      t.creatorFees = s.creatorFees + (worth s c * k.feeBps / 10000 - worth s c * k.feeBps / 10000 / 5)) ∧
    (s.early → t.padFees = s.padFees ∧ t.creatorFees = s.creatorFees) := by
  rw [← choices_stay r]
  simp only [step] at h
  split at h <;> cases h
  constructor <;> intro e
  · rw [show bpsNow s = s.cfg.feeBps from ite_eq_right e]; exact ⟨rfl, rfl⟩
  · rw [show bpsNow s = 0 from ite_eq_left e]; simp [fee, creatorPart, padPart]

/-- And whatever was picked, it is never more than 2 % of a trade. -/
theorem fee_at_most {k : Choices} (ok : k.Ok) (x : Nat) : 50 * fee k.feeBps x ≤ x := by
  unfold fee
  have := Nat.mul_le_mul_left x ok.fee
  omega

/-! ## A coin that stays on its curve -/

/-- **6. It stays.** If the creator picked so, no history of instructions graduates the coin, and none ever can. -/
theorem never_graduates {k : Choices} {s : State} (r : Reachable k s) (no : k.graduates = .never) :
    s.pool = false ∧ step s .graduate = none := by
  constructor
  · induction r with
    | none => rfl
    | next op r' e ih =>
      cases op <;> simp only [step] at e <;> (try split at e) <;> cases e <;> try exact ih
      rename_i hc
      have := hc.2
      rw [choices_stay r', no] at this
      rcases this with ⟨w, _⟩ | ⟨w, _⟩ <;> cases w
  · simp only [step]
    exact ite_eq_right fun q => by have := q.2; rw [choices_stay r, no] at this; rcases this with ⟨w, _⟩ | ⟨w, _⟩ <;> cases w

/-- **7. On a curve all the money is for the holders.** At any moment one sale of every coin outside the vault leaves at
least the SOL that was never there, so it never needs SOL that nobody paid in. What it is worth is at most what the
account holds beyond the unpaid fees. -/
theorem curve_covers_all {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) (no : k.graduates = .never) :
    k.v0 + worth s s.out ≤ s.vSol ∧ worth s s.out + s.creatorFees + s.padFees ≤ s.sol := by
  have g := good ok r
  have p := (never_graduates r no).1
  have g5 := g.covered; have g6 := g.coins; have g7 := g.vaultMax
  have hl := (sell_leaves g (c := s.out) (by unfold State.out; omega)).1
  have e : gapSol s.cfg s.pool = k.v0 := by rw [p, choices_stay r]; unfold gapSol; rw [no]
  rw [e] at g5 hl
  exact ⟨hl, by omega⟩

/-! ## The creator's held coins -/

/-- The times at which the instructions of a history ran are all at most `T`. -/
inductive Until (T : Nat) (s : State) : State → Prop
  | none : Until T s s
  | next {t u : State} (op : Op) : Until T s t → step t op = some u →
      (∀ now c, op = .release now c → now ≤ T) → Until T s u

theorem Until.steps {T : Nat} {s t : State} (h : Until T s t) : Steps s t := by
  induction h with
  | none => exact .none
  | next op _ e _ ih => exact .next op ih e

/-- **8. Never early.** At any time `T`, the creator has taken no more of the held coins than the dates allow: nothing
before the cliff, and then only the share of the time that has passed. -/
theorem held_never_early {k : Choices} {T : Nat} {s : State} (r : Until T (start k) s) :
    s.taken ≤ free k s.held T := by
  induction r with
  | none => exact Nat.zero_le _
  | next op r e times ih =>
    have c := choices_stay r.steps
    cases op <;> simp only [step] at e <;> (try split at e) <;> cases e <;> try exact ih
    · exact Nat.le_trans ih (free_more (Nat.le_add_right ..))
    · rename_i now n hc
      have := hc.2
      rw [c] at this
      exact Nat.le_trans this (free_later (times now n rfl))

/-- So before the cliff all of them are still in the vault, on top of every coin that the formula counts. -/
theorem nothing_before_cliff {k : Choices} {T : Nat} {s : State} (ok : k.Ok) (r : Until T (start k) s) (h : T < k.cliff) :
    s.taken = 0 ∧ s.vTok + s.held ≤ s.vault + gapTok s.cfg.graduates s.pool := by
  have a := held_never_early r
  unfold free at a
  rw [ite_eq_left h] at a
  have := (good ok r.steps).coins
  exact ⟨by omega, by omega⟩

/-- **9. The held coins are really there.** The vault holds all the coins that the formula counts, and the held ones on top. -/
theorem held_is_there {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) :
    (s.vTok - gapTok s.cfg.graduates s.pool) + (s.held - s.taken) ≤ s.vault := by
  have g := good ok r
  have := g.coins; have := g.vTokLow; have := gap_le_min s.cfg.graduates s.pool
  omega

/-- **10. Nobody pays for them.** When held coins come out, the price, the SOL and the fees are the same before and after. -/
theorem release_moves_only_held {s t : State} {now c : Nat} (h : step s (.release now c) = some t) :
    t.vSol = s.vSol ∧ t.vTok = s.vTok ∧ t.sol = s.sol ∧ t.creatorFees = s.creatorFees ∧ t.padFees = s.padFees ∧
    s.vault - t.vault ≤ c ∧ t.taken = s.taken + c := by
  simp only [step] at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, rfl⟩

/-- **11. The creator gets the same price as everybody.** A held buy changes the formula, the fees and the SOL exactly as
the same buy by anybody else. Only the coins stay in the vault. -/
theorem held_buy_is_a_buy {s t : State} {now l : Nat} (h : step s (.buyHeld now l) = some t) :
    step s (.buy l) = some { t with held := s.held, vault := s.vault - buyCoins s l } := by
  simp only [step] at h ⊢
  split at h
  · rename_i hc; cases h; rw [ite_eq_left ⟨hc.2.1, hc.2.2⟩]
  · cases h

/-- From `stop` on the creator can take all that is left. -/
theorem all_at_the_end {k : Choices} {s : State} (r : Reachable k s) {now : Nat} (d : k.cliff ≤ k.stop) (h : k.stop ≤ now)
    (left : s.taken < s.held) : ∃ t, step s (.release now (s.held - s.taken)) = some t ∧ t.taken = s.held := by
  have e : free s.cfg s.held now = s.held := by
    rw [choices_stay r]; unfold free; rw [ite_eq_right (by omega), ite_eq_left h]
  refine ⟨_, by simp only [step]; exact ite_eq_left ⟨by omega, by rw [e]; omega⟩, ?_⟩
  dsimp only; omega

/-! ## One price for everybody, or the money back: a coin with a goal -/

/-- **12. One price.** Before the goal is reached every lamport buys the same number of coins, whoever comes, however big
the buy and whatever happened before. There is no fee: all of it goes into the account. -/
theorem same_price {k : Choices} {s t : State} {l : Nat} (r : Reachable k s) (e : s.early) (h : step s (.buy l) = some t) :
    s.vTok = t.vTok + l * k.rate ∧ t.vSol = s.vSol + l ∧ t.sol = s.sol + l := by
  have c := choices_stay r
  have b : buyCoins s l = l * s.cfg.rate := ite_eq_left e
  have n : net (bpsNow s) l = l := by rw [show bpsNow s = 0 from ite_eq_left e]; unfold net fee; omega
  simp only [step] at h
  split at h
  · rename_i hc
    have := hc.2
    rw [(early_gaps e).2.2] at this
    have hH : HALF = 500000000000000 := rfl
    cases h; dsimp only
    rw [n, b, c] at *
    exact ⟨by omega, rfl, rfl⟩
  · cases h

/-- **13. The money back.** What `l` lamports bought can be brought back for exactly those `l` lamports, at any moment
before the graduation: nothing that anybody does in between makes it less. -/
theorem full_refund {k : Choices} {s t u : State} {l : Nat} (ok : k.Ok) (r : Reachable k s) (e : s.early)
    (h : step s (.buy l) = some t) (after : Steps t u) (p : u.pool = false) (have_ : l * k.rate ≤ u.out) :
    ∃ w, step u (.sell (l * k.rate)) = some w ∧ u.sol = w.sol + l := by
  have ru : Reachable k u := by
    have rt : Reachable k t := .next _ r h
    clear h p have_
    induction after with
    | none => exact rt
    | next op _ x ih => exact .next op ih x
  have c := choices_stay ru
  have w : k.graduates = .goal := by rw [← choices_stay r]; exact e.2
  have eu : u.early := ⟨p, by rw [c]; exact w⟩
  have pos := rate_pos ok w
  have l0 : 0 < l * k.rate := by
    simp only [step] at h
    split at h
    · rename_i hc
      have := hc.1
      rw [show buyCoins s l = l * s.cfg.rate from ite_eq_left e, choices_stay r] at this
      exact this
    · cases h
  obtain ⟨x, hx, paid⟩ := can_always_sell ok ru l0 (fun _ => by rw [c]; exact Nat.mul_mod_left ..) have_
  refine ⟨x, hx, ?_⟩
  have : pays u (l * k.rate) = l := by
    unfold pays
    rw [show bpsNow u = 0 from ite_eq_left eu, show worth u (l * k.rate) = l * k.rate / u.cfg.rate from ite_eq_left eu, c,
      Nat.mul_div_cancel _ pos]
    unfold net fee; omega
  omega

/-- **14. All of them together.** Before the goal is reached the account holds exactly what the sold coins cost, or more:
everybody can get the money back, and nobody has to be first. -/
theorem everybody_together {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) (e : s.early) :
    s.vSol * k.rate = SUPPLY - s.vTok ∧ s.out ≤ s.vSol * k.rate ∧ s.vSol ≤ s.sol := by
  have g := good ok r
  obtain ⟨a, a1, a2⟩ := g.even e
  have b := g.covered; have d := g.coins; have m := g.vaultMax
  rw [(early_gaps e).1] at b
  rw [(early_gaps e).2.1] at d
  rw [choices_stay r] at a
  unfold State.out
  omega

/-- The same, sale by sale: any number of people with coins for `ls` lamports leave one after the other, and each gets
exactly what was paid. -/
theorem everybody_leaves {k : Choices} (ok : k.Ok) (w : k.graduates = .goal) : ∀ (ls : List Nat) {s : State}, Reachable k s → s.early →
    (∀ l ∈ ls, 0 < l) → ls.sum * k.rate ≤ s.out → ∃ t, Steps s t ∧ t.early ∧ s.sol = t.sol + ls.sum := by
  intro ls
  induction ls with
  | nil => intro s _ e _ _; exact ⟨s, .none, e, rfl⟩
  | cons l ls ih =>
    intro s r e pos enough
    rw [List.sum_cons, Nat.add_mul] at enough
    have c := choices_stay r
    have rp := rate_pos ok w
    obtain ⟨x, hx, paid⟩ := can_always_sell ok r (c := l * k.rate) (Nat.mul_pos (pos l (List.mem_cons_self ..)) rp)
      (fun _ => by rw [c]; exact Nat.mul_mod_left ..) (by omega)
    have worth_ : pays s (l * k.rate) = l := by
      unfold pays
      rw [show bpsNow s = 0 from ite_eq_left e, show worth s (l * k.rate) = l * k.rate / s.cfg.rate from ite_eq_left e, c,
        Nat.mul_div_cancel _ rp]
      unfold net fee; omega
    have shape : x.early ∧ x.out + l * k.rate = s.out := by
      have gm := (good ok r).vaultMax
      simp only [step] at hx
      split at hx <;> cases hx
      refine ⟨e, ?_⟩
      unfold State.out at *; dsimp only; omega
    obtain ⟨t, st, et, sum⟩ := ih (.next _ r hx) shape.1 (fun l' h => pos l' (List.mem_cons_of_mem _ h)) (by omega)
    refine ⟨t, ?_, et, by rw [List.sum_cons]; omega⟩
    clear sum et ih
    induction st with
    | none => exact .next _ .none hx
    | next op _ z ih' => exact .next op ih' z

/-- **15. Nobody takes SOL before the goal.** The only thing that lowers the SOL is somebody who brings coins back. There
are no fees to pay out, and the creator has no other way to it than everybody else. -/
theorem only_refunds {k : Choices} {s t : State} {op : Op} (ok : k.Ok) (r : Reachable k s) (e : s.early) (h : step s op = some t)
    (less : t.sol < s.sol) : ∃ c, op = .sell c ∧ t.vault = s.vault + c ∧ s.sol = t.sol + c / k.rate := by
  obtain ⟨_, a1, a2⟩ := (good ok r).even e
  rcases only_sales_and_fees h less with ⟨c, x, y, z⟩ | ⟨_, x⟩ | ⟨_, x⟩
  · refine ⟨c, x, y, ?_⟩
    have : pays s c = c / k.rate := by
      unfold pays
      rw [show bpsNow s = 0 from ite_eq_left e, show worth s c = c / s.cfg.rate from ite_eq_left e, choices_stay r]
      generalize c / k.rate = y
      unfold net fee; omega
    omega
  · omega
  · omega

/-- **16. Anybody can finish it, and nobody can block it.** As long as the goal isn't reached, one buy of exactly the SOL
that is missing is accepted, and then the coin can graduate. No sale can leave a remainder that no buy fills. -/
theorem goal_in_reach {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) (e : s.early) (more : s.vTok ≠ HALF) :
    s.vSol < k.v0 ∧ ∃ t, step s (.buy (k.v0 - s.vSol)) = some t ∧ Ready t := by
  have g := good ok r
  have c := choices_stay r
  have w : k.graduates = .goal := by rw [← c]; exact e.2
  have rp := rate_pos ok w
  have hr := rate_goal ok w
  have a := (g.even e).1
  have low := g.vTokLow
  rw [(early_gaps e).2.2] at low
  rw [c] at a
  have hH : HALF = 500000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  have lt : s.vSol < k.v0 := by
    refine Nat.lt_of_mul_lt_mul_right (a := k.rate) ?_
    omega
  have b : buyCoins s (k.v0 - s.vSol) = s.vTok - HALF := by
    rw [show buyCoins s (k.v0 - s.vSol) = (k.v0 - s.vSol) * s.cfg.rate from ite_eq_left e, c, Nat.sub_mul]
    omega
  have ok_ : 0 < buyCoins s (k.v0 - s.vSol) ∧ minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s (k.v0 - s.vSol) := by
    rw [(early_gaps e).2.2]; omega
  refine ⟨lt, _, by simp only [step]; exact ite_eq_left ok_, ?_⟩
  refine ⟨e.1, .inr ⟨e.2, ?_⟩⟩
  show s.vTok - buyCoins s (k.v0 - s.vSol) = HALF
  omega

/-- **17. The pool opens at the price that everybody paid.** At the graduation the goal is in the account to the lamport,
half of the coins are in the pool next to it, and nothing changes but the stage. -/
theorem opens_at_that_price {k : Choices} {s t : State} (ok : k.Ok) (r : Reachable k s) (w : k.graduates = .goal)
    (h : step s .graduate = some t) :
    t = { s with pool := true } ∧ t.vSol = k.v0 ∧ t.vTok = HALF ∧ t.vSol * k.rate = t.vTok ∧ k.v0 ≤ t.sol := by
  have c := choices_stay r
  have g := good ok r
  simp only [step] at h
  split at h
  · rename_i hc
    obtain ⟨p, way⟩ := hc
    have half : s.vTok = HALF := by
      rcases way with ⟨x, _⟩ | ⟨_, x⟩
      · rw [c, w] at x; cases x
      · exact x
    have e : s.early := ⟨p, by rw [c]; exact w⟩
    have a := (g.even e).1
    have cov := g.covered
    rw [(early_gaps e).1] at cov
    have e0 : gapSol s.cfg false = 0 := by rw [c]; unfold gapSol; rw [w]
    have e1 : gapTok s.cfg.graduates false = 0 := by rw [c, w]; rfl
    injection h with h
    rw [e0, e1, Nat.sub_zero, Nat.sub_zero] at h
    subst h
    rw [c, half] at a
    have hH : HALF = 500000000000000 := rfl
    have hS : SUPPLY = 1000000000000000 := rfl
    have v : s.vSol = k.v0 := by
      refine Nat.eq_of_mul_eq_mul_right (rate_pos ok w) ?_
      have := rate_goal ok w
      omega
    refine ⟨rfl, v, half, ?_, ?_⟩
    · show s.vSol * k.rate = s.vTok
      omega
    · show k.v0 ≤ s.sol
      omega
  · cases h

/-! ## Graduation, for a coin whose creator picked it -/

/-- What an accepted graduation is. -/
theorem graduate_eq {s t : State} (h : step s .graduate = some t) :
    Ready s ∧ t = { s with pool := true, vSol := s.vSol - gapSol s.cfg false, vTok := s.vTok - gapTok s.cfg.graduates false } := by
  simp only [step] at h
  split at h
  · rename_i r; injection h with h; exact ⟨r, h.symm⟩
  · cases h

/-- **18. Graduation moves nothing.** The SOL, the coins in the vault, the held coins and the unpaid fees are the same
before and after. -/
theorem graduation_moves_nothing {s t : State} (h : step s .graduate = some t) :
    t.sol = s.sol ∧ t.vault = s.vault ∧ t.held = s.held ∧ t.taken = s.taken ∧
    t.creatorFees = s.creatorFees ∧ t.padFees = s.padFees := by
  obtain ⟨_, rfl⟩ := graduate_eq h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A graduated coin stays graduated. -/
theorem stays_graduated {s t : State} (h : Steps s t) (p : s.pool = true) : t.pool = true := by
  induction h with
  | none => exact p
  | next op _ e ih =>
    cases op <;> simp only [step] at e <;> (try split at e) <;> (try cases e) <;> first | exact ih | rfl

/-- **19. Only once.** After a graduation, and any number of instructions, no other one is accepted. -/
theorem graduates_once {s t u : State} (h : step s .graduate = some t) (r : Steps t u) : step u .graduate = none := by
  obtain ⟨_, e⟩ := graduate_eq h
  have p := stays_graduated r (by rw [e])
  simp only [step]
  exact ite_eq_right fun q => by have := q.1; rw [p] at this; cases this

/-- **20. Nobody can hold it back.** At the right moment graduation is accepted, whoever asks. -/
theorem graduation_accepted {s : State} (r : Ready s) : ∃ t, step s .graduate = some t ∧ t.pool = true :=
  ⟨_, by simp only [step]; exact ite_eq_left r, rfl⟩

/-- **21. The moment comes before the stop.** A curve that has sold down to 279,873,000 coins in its formula can graduate,
whatever SOL its formula started with. It stops selling only at 279,000,000. -/
theorem moment_before_stop {k : Choices} {s : State} (ok : k.Ok) (r : Reachable k s) (yes : k.graduates = .curve)
    (p : s.pool = false) (h : s.vTok ≤ 279873000000000) : Ready s := by
  have g := good ok r
  have prod := g.curve
  have w : s.cfg.graduates = .curve := by rw [choices_stay r]; exact yes
  rw [p] at prod
  unfold gapSol at prod
  rw [w] at prod
  simp only [gapTok] at prod
  refine ⟨p, .inl ⟨w, ?_⟩⟩
  have v := g.ok.v0Low
  have hT : SUPPLY + GAP = 1073000000000000 := rfl
  have hG : GAP = 73000000000000 := rfl
  have sq := Nat.mul_le_mul h h
  have a : s.cfg.v0 * (s.vTok * s.vTok) < s.cfg.v0 * (GAP * (SUPPLY + GAP)) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt sq (by decide)) (by omega)
  have b := Nat.mul_le_mul_left GAP prod
  have c : s.cfg.v0 * s.vTok * s.vTok < GAP * s.vSol * s.vTok := by
    have e1 : s.cfg.v0 * s.vTok * s.vTok = s.cfg.v0 * (s.vTok * s.vTok) := Nat.mul_assoc ..
    have e2 : GAP * s.vSol * s.vTok = GAP * (s.vSol * s.vTok) := Nat.mul_assoc ..
    have e3 : s.cfg.v0 * (GAP * (SUPPLY + GAP)) = GAP * (s.cfg.v0 * (SUPPLY + GAP)) := Nat.mul_left_comm ..
    omega
  exact Nat.lt_of_mul_lt_mul_right c

/-- **22. The price doesn't fall.** SOL for a coin after the graduation, `t.vSol / t.vTok`, is not less than before. -/
theorem price_kept {k : Choices} {s t : State} (ok : k.Ok) (r : Reachable k s) (h : step s .graduate = some t) :
    s.vSol * t.vTok ≤ t.vSol * s.vTok := by
  obtain ⟨⟨p, way⟩, rfl⟩ := graduate_eq h
  have low := (good ok r).vSolLow
  rw [p] at low
  dsimp only
  rcases way with ⟨w, price⟩ | ⟨w, _⟩
  · have e0 : gapSol s.cfg false = s.cfg.v0 := by unfold gapSol; rw [w]
    rw [e0] at low ⊢
    rw [w]
    simp only [gapTok]
    rw [Nat.mul_sub, Nat.sub_mul]
    have := Nat.mul_comm s.vSol GAP
    omega
  · have e0 : gapSol s.cfg false = 0 := by unfold gapSol; rw [w]
    rw [e0, w]
    exact Nat.le_refl _

/-- In the pool no instruction lowers `vSol * vTok`. -/
theorem product_step {s t : State} {op : Op} (p : s.pool = true) (h : step s op = some t) : s.vSol * s.vTok ≤ t.vSol * t.vTok := by
  have n : ¬ s.early := fun e => by have := e.1; rw [p] at this; cases this
  have b : ∀ l, buyCoins s l = coinsFor s.vSol s.vTok (net (bpsNow s) l) := fun _ => ite_eq_right n
  have w : ∀ c, worth s c = solFor s.vSol s.vTok c := fun _ => ite_eq_right n
  cases op with
  | graduate => have := (graduate_eq h).1.1; rw [p] at this; cases this
  | buy l => simp only [step] at h; split at h; · cases h; dsimp only; rw [b]; exact buy_curve ..
             · cases h
  | buyHeld _ l => simp only [step] at h; split at h; · cases h; dsimp only; rw [b]; exact buy_curve ..
                   · cases h
  | sell c => simp only [step] at h; split at h; · cases h; dsimp only; rw [w]; exact sell_curve ..
              · cases h
  | _ => simp only [step] at h; (try split at h) <;> cases h <;> exact Nat.le_refl _

theorem liquidity_stays {s t : State} (p : s.pool = true) (h : Steps s t) : s.vSol * s.vTok ≤ t.vSol * t.vTok := by
  induction h with
  | none => exact Nat.le_refl _
  | next _ r e ih => exact Nat.le_trans ih (product_step (stays_graduated r p) e)

/-- **23. A floor from then on.** A coin that graduates with `t.vSol` lamports and `t.vTok` coins always keeps at least the
share `t.vTok / SUPPLY` of those lamports, even if every coin in the world is sold into the pool. Fees come on top. -/
theorem floor {k : Choices} {s t u : State} (ok : k.Ok) (r : Reachable k s) (h : step s .graduate = some t) (after : Steps t u) :
    t.vSol * t.vTok ≤ u.vSol * SUPPLY ∧ u.vSol + u.creatorFees + u.padFees ≤ u.sol := by
  have gt := good_step (good ok r) h
  have p : t.pool = true := by rw [(graduate_eq h).2]
  have g := good_steps gt after
  have pu := stays_graduated after p
  have cov := g.covered; have co := g.coins; have mx := g.vaultMax
  rw [pu] at cov co
  simp only [gapSol, gapTok] at cov co
  exact ⟨Nat.le_trans (liquidity_stays p after) (Nat.mul_le_mul_left _ (by omega)), by omega⟩

/-- **24. The pool is never thin.** However the trades before went, a coin leaves its curve with at least 17/6 of the SOL that its
formula started with (85 SOL for 30), and with at least 206,000,000 coins in its pool. -/
theorem never_thin {k : Choices} {s t : State} (ok : k.Ok) (r : Reachable k s) (w : k.graduates = .curve) (h : step s .graduate = some t) :
    17 * k.v0 ≤ 6 * t.vSol ∧ 206000000000000 ≤ t.vTok := by
  have g := good ok r
  obtain ⟨⟨p, way⟩, rfl⟩ := graduate_eq h
  have gr : s.cfg.graduates = .curve := by rw [choices_stay r]; exact w
  have price : s.cfg.v0 * s.vTok < GAP * s.vSol := by
    rcases way with ⟨_, x⟩ | ⟨x, _⟩
    · exact x
    · rw [gr] at x; cases x
  have low := g.vTokLow; have prod := g.curve
  have e0 : gapSol s.cfg false = s.cfg.v0 := by unfold gapSol; rw [gr]
  rw [p] at low prod
  rw [e0] at prod ⊢
  rw [gr] at low prod ⊢
  have hS : SUPPLY + GAP = 1073000000000000 := rfl
  have hG : GAP = 73000000000000 := rfl
  have hP : STOP = 279000000000000 := rfl
  simp only [gapTok, minTok] at low prod ⊢
  rw [choices_stay r] at price prod ⊢
  refine ⟨?_, by omega⟩
  -- otherwise 6 · vSol < 23 · v0, and then vSol² is too small
  refine Nat.le_of_not_lt fun lt => ?_
  have small : 6 * s.vSol ≤ 23 * k.v0 := by omega
  have v := ok.v0Low
  have a : k.v0 * (k.v0 * (SUPPLY + GAP)) ≤ GAP * (s.vSol * s.vSol) := by
    have x := Nat.mul_le_mul_left k.v0 prod
    have y := Nat.mul_le_mul_left s.vSol (Nat.le_of_lt price)
    have e1 : k.v0 * (s.vSol * s.vTok) = s.vSol * (k.v0 * s.vTok) := Nat.mul_left_comm ..
    have e2 : s.vSol * (GAP * s.vSol) = GAP * (s.vSol * s.vSol) := Nat.mul_left_comm ..
    omega
  have b := Nat.mul_le_mul small small
  have e3 : 6 * s.vSol * (6 * s.vSol) = 36 * (s.vSol * s.vSol) := by
    rw [Nat.mul_mul_mul_comm]
  have e4 : 23 * k.v0 * (23 * k.v0) = 529 * (k.v0 * k.v0) := by
    rw [Nat.mul_mul_mul_comm]
  have e5 : k.v0 * (k.v0 * (SUPPLY + GAP)) = (SUPPLY + GAP) * (k.v0 * k.v0) := by
    rw [← Nat.mul_assoc, Nat.mul_comm]
  have pos : 0 < k.v0 * k.v0 := Nat.mul_pos (by omega) (by omega)
  rw [e5, hS, hG] at a
  rw [e3, e4] at b
  omega

/-- So at least 0.5836 of that SOL stays in every coin that left a curve, for good (17.51 SOL for 30), even if everybody
sells everything. With a goal it is half of the goal. -/
theorem floor_of_all {k : Choices} {s t u : State} (ok : k.Ok) (r : Reachable k s) (h : step s .graduate = some t)
    (after : Steps t u) :
    (k.graduates = .curve → 3502 * k.v0 ≤ 6000 * u.vSol) ∧ (k.graduates = .goal → k.v0 ≤ 2 * u.vSol) ∧
    u.vSol + u.creatorFees + u.padFees ≤ u.sol := by
  obtain ⟨a, b⟩ := floor ok r h after
  have hS : SUPPLY = 1000000000000000 := rfl
  refine ⟨fun w => ?_, fun w => ?_, b⟩
  · obtain ⟨c, d⟩ := never_thin ok r w h
    have m := Nat.mul_le_mul c d
    have e : 6 * t.vSol * t.vTok = 6 * (t.vSol * t.vTok) := Nat.mul_assoc ..
    rw [hS] at a
    omega
  · obtain ⟨_, x, y, _⟩ := opens_at_that_price ok r w h
    have hH : HALF = 500000000000000 := rfl
    rw [x, y, hS, hH] at a
    omega

/-- The promises are not empty: with 30 SOL and 1 %, a buy of 1 SOL on a new coin goes through, and with a goal of 1 SOL
one buy of 1 SOL reaches it. -/
example : ∃ t, step (start ⟨100, .curve, 0, 0, 30000000000⟩) (.buy 1000000000) = some t ∧ 0 < t.out := by
  refine ⟨_, by simp only [step]; exact ite_eq_left (by decide), by decide⟩
example : ∃ t, step (start ⟨100, .goal, 0, 0, 1000000000⟩) (.buy 1000000000) = some t ∧ Ready t := by
  refine ⟨_, by simp only [step]; exact ite_eq_left (by decide), by decide⟩

/-- A new coin can't graduate. -/
theorem not_at_once (k : Choices) (ok : k.Ok) : step (start k) .graduate = none := by
  simp only [step]
  refine ite_eq_right fun q => ?_
  have hG : GAP = 73000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  have := ok.v0Low
  rcases q.2 with ⟨w, x⟩ | ⟨w, x⟩
  · have w' : k.graduates = .curve := w
    have e0 : gapSol k false = k.v0 := by unfold gapSol; rw [w']
    simp only [start, e0, w', gapTok, hG, hS] at x
    omega
  · have w' : k.graduates = .goal := w
    simp only [start, w', gapTok] at x
    exact absurd x (by decide)

end Promises.Rules
