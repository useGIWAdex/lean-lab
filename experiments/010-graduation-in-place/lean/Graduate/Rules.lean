/-
  The rules of a coin that graduates without moving, in plain natural numbers, and what follows from them for every
  possible history of trades.

  One coin, one account, two stages. In the first stage it is the curve of experiment 001. Its formula starts at 30 SOL
  against 1,073,000,000 coins, and 30 SOL and 73,000,000 coins of that are numbers and not money. When the right moment
  has come, anybody may graduate the coin: those two numbers are taken out of the formula. From then on both sides of the
  formula are really there, and it is the pool of experiment 009. No SOL and no coin moves.
-/
namespace Graduate.Rules

/-- All coins there will ever be, with 6 decimals: 1,000,000,000. -/
def SUPPLY : Nat := 1000000000000000
/-- The part of the curve's formula that is not money: 30 SOL and 73,000,000 coins. -/
def V0 : Nat := 30000000000
def GAP : Nat := 73000000000000
/-- The formula starts with all coins and the 73,000,000 that don't exist. -/
def T0 : Nat := 1073000000000000

/-- The same two numbers in each stage: in the pool nothing is missing. -/
def gapSol : (pool : Bool) → Nat
  | false => V0
  | true => 0
def gapTok : (pool : Bool) → Nat
  | false => GAP
  | true => 0

/-- The curve stops selling here, a little after the right moment for graduation (279,873,185 coins in the formula).
Without this stop somebody could buy nearly everything, graduate the coin into a pool with hardly any coins in it, and
sell back for the SOL of all the others. -/
def STOP : Nat := 279000000000000
/-- The fewest coins that the formula may have after a buy. -/
def minTok : (pool : Bool) → Nat
  | false => STOP
  | true => 0

/-- The fee is 1 % of the SOL side of a trade, in both stages. -/
def fee (sol : Nat) : Nat := sol / 100
/-- One fifth of the fee is for the platform, the rest for the coin's creator. -/
def padPart (f : Nat) : Nat := f / 5
def creatorPart (f : Nat) : Nat := f - padPart f

/-- Coins that a buyer gets for `sol` (after the fee). -/
def coinsFor (vSol vTok sol : Nat) : Nat := sol * vTok / (vSol + sol)
/-- SOL that `coins` are worth when they are sold (before the fee). -/
def solFor (vSol vTok coins : Nat) : Nat := coins * vSol / (vTok + coins)

structure State where
  /-- has the coin graduated? -/
  pool : Bool
  /-- the two numbers of the price formula -/
  vSol : Nat
  vTok : Nat
  /-- fees that wait for the creator and for the platform -/
  creatorFees : Nat
  padFees : Nat
  /-- SOL in the account above the rent deposit, and coins in the vault -/
  sol : Nat
  vault : Nat

/-- A new coin: all coins in the vault, no SOL. -/
def start : State := ⟨false, V0, T0, 0, 0, 0, SUPPLY⟩

/-- Coins in people's wallets. -/
def State.out (s : State) : Nat := SUPPLY - s.vault

/-- The right moment: the coin is on its curve, and the pool's price would not be below the curve's. -/
def Ready (s : State) : Prop := s.pool = false ∧ V0 * s.vTok ≤ GAP * s.vSol
instance (s : State) : Decidable (Ready s) := inferInstanceAs (Decidable (_ ∧ _))

inductive Op where
  | buy (lamports : Nat)
  | sell (coins : Nat)
  | claimCreator
  | claimPad
  | graduate
  /-- anybody may send SOL to the account or coins to the vault without the program -/
  | giftSol (lamports : Nat)
  | giftCoins (coins : Nat)

def net (sol : Nat) : Nat := sol - fee sol

def buyCoins (s : State) (l : Nat) : Nat := coinsFor s.vSol s.vTok (net l)

/-- What the program does with an instruction; `none` = refused, nothing changes. -/
def step (s : State) : Op → Option State
  | .buy l =>
    if 0 < l ∧ 0 < buyCoins s l ∧ minTok s.pool ≤ s.vTok - buyCoins s l then
      some { pool := s.pool, vSol := s.vSol + net l, vTok := s.vTok - buyCoins s l,
             creatorFees := s.creatorFees + creatorPart (fee l), padFees := s.padFees + padPart (fee l),
             sol := s.sol + l, vault := s.vault - buyCoins s l }
    else none
  | .sell c =>
    if 0 < c ∧ c ≤ s.out ∧ s.vTok + c ≤ SUPPLY + gapTok s.pool ∧ net (solFor s.vSol s.vTok c) ≤ s.sol then
      some { pool := s.pool, vSol := s.vSol - solFor s.vSol s.vTok c, vTok := s.vTok + c,
             creatorFees := s.creatorFees + creatorPart (fee (solFor s.vSol s.vTok c)),
             padFees := s.padFees + padPart (fee (solFor s.vSol s.vTok c)),
             sol := s.sol - net (solFor s.vSol s.vTok c), vault := s.vault + c }
    else none
  | .claimCreator =>
    if s.creatorFees ≤ s.sol then some { s with creatorFees := 0, sol := s.sol - s.creatorFees } else none
  | .claimPad =>
    if s.padFees ≤ s.sol then some { s with padFees := 0, sol := s.sol - s.padFees } else none
  | .graduate =>
    if Ready s then some { s with pool := true, vSol := s.vSol - V0, vTok := s.vTok - GAP } else none
  | .giftSol l => some { s with sol := s.sol + l }
  | .giftCoins c => if c ≤ s.out then some { s with vault := s.vault + c } else none

/-- Any number of instructions, in any order. -/
inductive Steps (s : State) : State → Prop
  | none : Steps s s
  | next {t u : State} (op : Op) : Steps s t → step t op = some u → Steps s u

/-- Every state that some history of instructions can lead to. -/
abbrev Reachable (s : State) : Prop := Steps start s

/-- What is always true, in both stages. -/
structure Good (s : State) : Prop where
  solPos : 0 < s.vSol
  tokPos : 0 < s.vTok
  vSolLow : gapSol s.pool ≤ s.vSol
  vTokLow : minTok s.pool ≤ s.vTok
  curve : gapSol s.pool * (SUPPLY + gapTok s.pool) ≤ s.vSol * s.vTok
  /-- the SOL covers the real part of the formula's side, and every fee -/
  covered : (s.vSol - gapSol s.pool) + s.creatorFees + s.padFees ≤ s.sol
  /-- the real coins of the formula's side are in the vault -/
  coins : s.vTok ≤ s.vault + gapTok s.pool
  vaultMax : s.vault ≤ SUPPLY

theorem gapTok_le (p : Bool) : gapTok p ≤ GAP := by cases p <;> decide
theorem Good.vTokHigh {s : State} (g : Good s) : s.vTok ≤ SUPPLY + gapTok s.pool := by
  have := g.coins; have := g.vaultMax; omega

theorem fee_le (x : Nat) : fee x ≤ x := Nat.div_le_self ..
theorem parts (f : Nat) : creatorPart f + padPart f = f := by
  unfold creatorPart padPart; have := Nat.div_le_self f 5; omega
theorem net_fee (x : Nat) : net x + fee x = x := by unfold net; have := fee_le x; omega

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

/-- **The exit never closes.** In the first stage a sale leaves at least the 30 SOL that were never there: it takes only
SOL that buyers paid in. In the pool it takes less than all. -/
theorem sell_leaves {s : State} (g : Good s) {c : Nat} (h : s.vTok + c ≤ SUPPLY + gapTok s.pool) :
    gapSol s.pool + solFor s.vSol s.vTok c ≤ s.vSol ∧ solFor s.vSol s.vTok c < s.vSol := by
  have lt := solFor_lt (c := c) g.solPos g.tokPos
  refine ⟨?_, lt⟩
  have h1 := Nat.le_trans g.curve (sell_curve s.vSol s.vTok c)
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (s.vSol - solFor s.vSol s.vTok c) h)
  have h3 : gapSol s.pool ≤ s.vSol - solFor s.vSol s.vTok c :=
    Nat.le_of_mul_le_mul_right h2 (by have : 0 < SUPPLY := by decide
                                      omega)
  omega

theorem good_start : Good start := by
  constructor <;> decide

theorem good_step {s t : State} {op : Op} (g : Good s) (h : step s op = some t) : Good t := by
  have g0 := g
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := g
  cases op with
  | buy l =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨h0, h1, h2⟩ := hc
      injection h with h; subst h
      have hlt : buyCoins s l < s.vTok := coinsFor_lt g1 g2
      have hk : s.vSol * s.vTok ≤ (s.vSol + net l) * (s.vTok - buyCoins s l) := buy_curve ..
      have hp := parts (fee l)
      have hn := net_fee l
      constructor
      case curve => exact Nat.le_trans g5 hk
      all_goals dsimp only; omega
    · cases h
  | sell c =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨h0, h1, h2, h3⟩ := hc
      injection h with h; subst h
      obtain ⟨hl, hl'⟩ := sell_leaves g0 h2
      have hk := sell_curve s.vSol s.vTok c
      have hp := parts (fee (solFor s.vSol s.vTok c))
      have hn := net_fee (solFor s.vSol s.vTok c)
      unfold State.out at h1
      constructor
      case curve => exact Nat.le_trans g5 hk
      all_goals dsimp only; omega
    · cases h
  | claimCreator =>
    simp only [step] at h
    split at h
    · injection h with h; subst h; exact ⟨g1, g2, g3, g4, g5, by dsimp only; omega, g7, g8⟩
    · cases h
  | claimPad =>
    simp only [step] at h
    split at h
    · injection h with h; subst h; exact ⟨g1, g2, g3, g4, g5, by dsimp only; omega, g7, g8⟩
    · cases h
  | graduate =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨p, price⟩ := hc
      injection h with h; subst h
      have hV : V0 = 30000000000 := rfl
      have hG : GAP = 73000000000000 := rfl
      have hP : STOP = 279000000000000 := rfl
      rw [p] at g3 g4 g5 g6 g7
      simp only [gapSol, gapTok, minTok] at g3 g4 g5 g6 g7
      have hi : V0 < s.vSol := by rw [hV, hG] at price; omega
      constructor <;> simp only [gapSol, gapTok, minTok] <;> omega
    · cases h
  | giftSol l =>
    simp only [step] at h
    injection h with h; subst h; exact ⟨g1, g2, g3, g4, g5, by dsimp only; omega, g7, g8⟩
  | giftCoins c =>
    simp only [step] at h
    split at h
    · rename_i hc; unfold State.out at hc; injection h with h; subst h
      exact ⟨g1, g2, g3, g4, g5, g6, by dsimp only; omega, by dsimp only; omega⟩
    · cases h

theorem good_steps {s t : State} (g : Good s) (h : Steps s t) : Good t := by
  induction h with
  | none => exact g
  | next _ _ e ih => exact good_step ih e

theorem good {s : State} (r : Reachable s) : Good s := good_steps good_start r

/-! ## What we promise, before and after graduation -/

/-- **1. Fixed supply.** Whatever happened, the coins in the vault and in people's wallets are exactly 1,000,000,000. -/
theorem supply_fixed {s : State} (r : Reachable s) : s.vault + s.out = SUPPLY := by
  have := (good r).vaultMax; unfold State.out; omega

/-- **2. Everybody can always sell.** After any history, graduation included, any holder can sell any amount that is in
people's wallets, all of it at once included: the program does not refuse, and it has the SOL. -/
theorem can_always_sell {s : State} (r : Reachable s) {c : Nat} (h0 : 0 < c) (h : c ≤ s.out) :
    ∃ t, step s (.sell c) = some t ∧ s.sol = t.sol + net (solFor s.vSol s.vTok c) := by
  have g := good r
  have g5 := g.covered; have g6 := g.coins; have g7 := g.vaultMax
  have hT : s.vTok + c ≤ SUPPLY + gapTok s.pool := by unfold State.out at h; omega
  have hl := (sell_leaves g hT).1
  have hn := net_fee (solFor s.vSol s.vTok c)
  have hs : net (solFor s.vSol s.vTok c) ≤ s.sol := by omega
  refine ⟨_, by simp only [step]; exact ite_eq_left ⟨h0, h, hT, hs⟩, ?_⟩
  dsimp only; omega

/-- **3. Nobody can take the money out.** An instruction that lowers the coin's SOL is a sale, which pays the formula's
price for the coins that came back, or a payout of fees already earned. Graduation is not one of them. -/
theorem only_sales_and_fees {s t : State} {op : Op} (h : step s op = some t) (less : t.sol < s.sol) :
    (∃ c, op = .sell c ∧ t.vault = s.vault + c ∧ s.sol = t.sol + net (solFor s.vSol s.vTok c)) ∨
    (op = .claimCreator ∧ s.sol = t.sol + s.creatorFees) ∨
    (op = .claimPad ∧ s.sol = t.sol + s.padFees) := by
  cases op <;> simp only [step] at h <;> (try split at h) <;> (try cases h) <;> simp only at less ⊢
  · omega
  · rename_i c hc; left; exact ⟨c, rfl, rfl, by omega⟩
  · rename_i hc; right; left; exact ⟨trivial, by omega⟩
  · rename_i hc; right; right; exact ⟨trivial, by omega⟩
  all_goals omega

/-- After any history the fees are covered on top of the real SOL of the formula: paying them never touches the holders' SOL. -/
theorem fees_are_extra {s : State} (r : Reachable s) :
    (s.vSol - gapSol s.pool) + s.creatorFees + s.padFees ≤ s.sol := (good r).covered

/-- **4. The split is fixed.** A buy adds 1 % of the SOL to the fees: a fifth of it to the platform, the rest to the creator. -/
theorem buy_split {s t : State} {l : Nat} (h : step s (.buy l) = some t) :
    t.padFees = s.padFees + l / 100 / 5 ∧ t.creatorFees = s.creatorFees + (l / 100 - l / 100 / 5) := by
  simp only [step] at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · cases h

/-- The same for a sale. -/
theorem sell_split {s t : State} {c : Nat} (h : step s (.sell c) = some t) :
    let x := solFor s.vSol s.vTok c
    t.padFees = s.padFees + x / 100 / 5 ∧ t.creatorFees = s.creatorFees + (x / 100 - x / 100 / 5) := by
  simp only [step] at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · cases h

/-! ## Graduation -/

/-- What an accepted graduation is. -/
theorem graduate_eq {s t : State} (h : step s .graduate = some t) :
    Ready s ∧ t = { s with pool := true, vSol := s.vSol - V0, vTok := s.vTok - GAP } := by
  simp only [step] at h
  split at h
  · rename_i r; injection h with h; exact ⟨r, h.symm⟩
  · cases h

/-- **5. Graduation moves nothing.** The SOL, the coins in the vault and the unpaid fees are the same before and after.
There is no moment at which somebody else holds them. -/
theorem graduation_moves_nothing {s t : State} (h : step s .graduate = some t) :
    t.sol = s.sol ∧ t.vault = s.vault ∧ t.creatorFees = s.creatorFees ∧ t.padFees = s.padFees := by
  obtain ⟨_, rfl⟩ := graduate_eq h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A graduated coin stays graduated. -/
theorem stays_graduated {s t : State} (h : Steps s t) (p : s.pool = true) : t.pool = true := by
  induction h with
  | none => exact p
  | next op _ e ih =>
    cases op <;> simp only [step] at e <;> (try split at e) <;> (try cases e) <;> first | exact ih | rfl

/-- **6. Only once.** After a graduation, and any number of instructions, no other one is accepted. -/
theorem graduates_once {s t u : State} (h : step s .graduate = some t) (r : Steps t u) : step u .graduate = none := by
  obtain ⟨_, e⟩ := graduate_eq h
  have p := stays_graduated r (by rw [e])
  simp only [step]
  exact ite_eq_right fun q => by have := q.1; rw [p] at this; cases this

/-- **7. Nobody can hold it back.** At the right moment graduation is accepted, whoever asks. -/
theorem graduation_accepted {s : State} (r : Ready s) : ∃ t, step s .graduate = some t ∧ t.pool = true :=
  ⟨_, by simp only [step]; exact ite_eq_left r, rfl⟩

/-- **8. The price doesn't fall.** The pool starts at the curve's price or above it: SOL for a coin after, `t.vSol / t.vTok`,
is not less than before, `s.vSol / s.vTok`. -/
theorem price_kept {s t : State} (r : Reachable s) (h : step s .graduate = some t) : s.vSol * t.vTok ≤ t.vSol * s.vTok := by
  obtain ⟨⟨p, price⟩, rfl⟩ := graduate_eq h
  have low := (good r).vSolLow
  rw [p] at low
  dsimp only [gapSol] at low ⊢
  rw [Nat.mul_sub, Nat.sub_mul]
  have := Nat.mul_comm s.vSol GAP
  omega

/-- In the pool no instruction lowers `vSol * vTok`. -/
theorem product_step {s t : State} {op : Op} (p : s.pool = true) (h : step s op = some t) : s.vSol * s.vTok ≤ t.vSol * t.vTok := by
  cases op with
  | graduate => have := (graduate_eq h).1.1; rw [p] at this; cases this
  | buy l => simp only [step] at h; split at h; · cases h; exact buy_curve ..
             · cases h
  | sell c => simp only [step] at h; split at h; · cases h; exact sell_curve ..
              · cases h
  | _ => simp only [step] at h; (try split at h) <;> cases h <;> exact Nat.le_refl _

theorem liquidity_stays {s t : State} (p : s.pool = true) (h : Steps s t) : s.vSol * s.vTok ≤ t.vSol * t.vTok := by
  induction h with
  | none => exact Nat.le_refl _
  | next _ r e ih => exact Nat.le_trans ih (product_step (stays_graduated r p) e)

/-- **9. A floor from then on.** A coin that graduates with `t.vSol` lamports and `t.vTok` coins always keeps at least the
share `t.vTok / SUPPLY` of those lamports, even if every coin in the world is sold into the pool. Fees come on top. -/
theorem floor {s t u : State} (r : Reachable s) (h : step s .graduate = some t) (after : Steps t u) :
    t.vSol * t.vTok ≤ u.vSol * SUPPLY ∧ u.vSol + u.creatorFees + u.padFees ≤ u.sol := by
  have gt := good_step (good r) h
  have p : t.pool = true := by rw [(graduate_eq h).2]
  have g := good_steps gt after
  have pu := stays_graduated after p
  have cov := g.covered; have co := g.coins; have mx := g.vaultMax
  rw [pu] at cov co
  simp only [gapSol, gapTok] at cov co
  exact ⟨Nat.le_trans (liquidity_stays p after) (Nat.mul_le_mul_left _ (by omega)), by omega⟩

/-- **10. The pool is never thin.** However the trades before went, a coin graduates with at least 85 SOL and 206,000,000
coins in its pool. -/
theorem never_thin {s t : State} (r : Reachable s) (h : step s .graduate = some t) :
    85000000000 ≤ t.vSol ∧ 206000000000000 ≤ t.vTok := by
  have g := good r
  obtain ⟨⟨p, price⟩, rfl⟩ := graduate_eq h
  have low := g.vTokLow; have prod := g.curve
  rw [p] at low prod
  have hS : SUPPLY + GAP = 1073000000000000 := rfl
  have hV : V0 = 30000000000 := rfl
  have hG : GAP = 73000000000000 := rfl
  have hP : STOP = 279000000000000 := rfl
  simp only [gapSol, gapTok, minTok] at low prod ⊢
  refine ⟨?_, by omega⟩
  have a := Nat.le_trans (Nat.mul_le_mul_left V0 prod) (by
    calc V0 * (s.vSol * s.vTok) = s.vSol * (V0 * s.vTok) := Nat.mul_left_comm ..
      _ ≤ s.vSol * (GAP * s.vSol) := Nat.mul_le_mul_left _ price)
  refine Nat.le_of_not_lt fun lt => ?_
  have small : s.vSol ≤ 115000000000 := by omega
  have b := Nat.mul_le_mul small (Nat.mul_le_mul_left GAP small)
  rw [hV, hS] at a; rw [hG] at a b
  omega

/-- So at least 17.51 SOL stay in every graduated coin for good, even if everybody sells everything. -/
theorem floor_of_all {s t u : State} (r : Reachable s) (h : step s .graduate = some t) (after : Steps t u) :
    17510000000 ≤ u.vSol ∧ u.vSol + u.creatorFees + u.padFees ≤ u.sol := by
  obtain ⟨a, b⟩ := floor r h after
  obtain ⟨c, d⟩ := never_thin r h
  have m := Nat.mul_le_mul c d
  have hS : SUPPLY = 1000000000000000 := rfl
  rw [hS] at a
  exact ⟨by omega, b⟩

/-- The promises are not empty: a buy of 1 SOL on a new coin goes through. -/
example : ∃ t, step start (.buy 1000000000) = some t ∧ 0 < t.out := by
  refine ⟨_, by simp only [step]; exact ite_eq_left (by decide), by decide⟩

/-- A new coin can't graduate. -/
example : step start .graduate = none := by decide

end Graduate.Rules
