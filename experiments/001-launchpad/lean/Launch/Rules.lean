/-
  The rules of the launchpad, in plain natural numbers, and what follows from them for every
  possible history of trades.

  One coin, one curve. 1,000,000,000 coins are made once and put in the vault. The curve sells them
  for SOL and buys them back. There is no operator: the only ways that SOL leaves the curve are a
  sale and the two fixed fee shares.
-/
namespace Launch.Rules

/-- All coins there will ever be, with 6 decimals: 1,000,000,000. -/
def SUPPLY : Nat := 1000000000000000
/-- Where the price curve starts: 30 SOL against 1,073,000,000 coins. Both are numbers in the formula, not money. -/
def V0 : Nat := 30000000000
def T0 : Nat := 1073000000000000

/-- The fee is 1 % of the SOL side of a trade. -/
def fee (sol : Nat) : Nat := sol / 100
/-- One fifth of the fee is for the platform, the rest for the coin's creator. -/
def padPart (f : Nat) : Nat := f / 5
def creatorPart (f : Nat) : Nat := f - padPart f

/-- Coins that a buyer gets for `sol` (after the fee). -/
def coinsFor (vSol vTok sol : Nat) : Nat := sol * vTok / (vSol + sol)
/-- SOL that `coins` are worth when they are sold (before the fee). -/
def solFor (vSol vTok coins : Nat) : Nat := coins * vSol / (vTok + coins)

structure State where
  /-- the two numbers of the price formula -/
  vSol : Nat
  vTok : Nat
  /-- fees that wait for the creator and for the platform -/
  creatorFees : Nat
  padFees : Nat
  /-- SOL in the curve account above the rent deposit, and coins in the vault -/
  sol : Nat
  vault : Nat

/-- A new coin: all coins in the vault, no SOL. -/
def start : State := ⟨V0, T0, 0, 0, 0, SUPPLY⟩

/-- Coins in people's wallets. -/
def State.out (s : State) : Nat := SUPPLY - s.vault

inductive Op where
  | buy (lamports : Nat)
  | sell (coins : Nat)
  | claimCreator
  | claimPad
  /-- anybody may send SOL to the curve account or coins to the vault without the program -/
  | giftSol (lamports : Nat)
  | giftCoins (coins : Nat)

def net (sol : Nat) : Nat := sol - fee sol

def buyCoins (s : State) (l : Nat) : Nat := coinsFor s.vSol s.vTok (net l)

/-- What the program does with an instruction; `none` = refused, nothing changes. -/
def step (s : State) : Op → Option State
  | .buy l =>
    if 0 < l ∧ 0 < buyCoins s l ∧ T0 ≤ s.vTok - buyCoins s l + SUPPLY then
      some { vSol := s.vSol + net l, vTok := s.vTok - buyCoins s l,
             creatorFees := s.creatorFees + creatorPart (fee l), padFees := s.padFees + padPart (fee l),
             sol := s.sol + l, vault := s.vault - buyCoins s l }
    else none
  | .sell c =>
    if 0 < c ∧ c ≤ s.out ∧ s.vTok + c ≤ T0 ∧ net (solFor s.vSol s.vTok c) ≤ s.sol then
      some { vSol := s.vSol - solFor s.vSol s.vTok c, vTok := s.vTok + c,
             creatorFees := s.creatorFees + creatorPart (fee (solFor s.vSol s.vTok c)),
             padFees := s.padFees + padPart (fee (solFor s.vSol s.vTok c)),
             sol := s.sol - net (solFor s.vSol s.vTok c), vault := s.vault + c }
    else none
  | .claimCreator =>
    if s.creatorFees ≤ s.sol then some { s with creatorFees := 0, sol := s.sol - s.creatorFees } else none
  | .claimPad =>
    if s.padFees ≤ s.sol then some { s with padFees := 0, sol := s.sol - s.padFees } else none
  | .giftSol l => some { s with sol := s.sol + l }
  | .giftCoins c => if c ≤ s.out then some { s with vault := s.vault + c } else none

/-- Every state that some history of instructions can lead to. -/
inductive Reachable : State → Prop
  | start : Reachable start
  | step {s t : State} (op : Op) : Reachable s → step s op = some t → Reachable t

/-- What is always true. -/
structure Good (s : State) : Prop where
  vSolLow : V0 ≤ s.vSol
  vTokHigh : s.vTok ≤ T0
  vTokLow : T0 ≤ s.vTok + SUPPLY
  curve : V0 * T0 ≤ s.vSol * s.vTok
  /-- the SOL covers every coin sold and every fee -/
  covered : (s.vSol - V0) + s.creatorFees + s.padFees ≤ s.sol
  /-- no coin is outside the vault that the curve did not sell -/
  coins : SUPPLY ≤ s.vault + (T0 - s.vTok)
  vaultMax : s.vault ≤ SUPPLY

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

/-- **The exit never closes.** While at most `T0` coins are on the formula's side after the sale, the sale
leaves at least the 30 SOL that were never there: it takes only SOL that buyers paid in. -/
theorem sell_leaves {s : State} (g : Good s) {c : Nat} (h : s.vTok + c ≤ T0) :
    V0 + solFor s.vSol s.vTok c ≤ s.vSol := by
  have h1 := Nat.le_trans g.curve (sell_curve s.vSol s.vTok c)
  have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left (s.vSol - solFor s.vSol s.vTok c) h)
  have h3 : V0 ≤ s.vSol - solFor s.vSol s.vTok c := Nat.le_of_mul_le_mul_right h2 (by decide)
  have : 0 < V0 := by decide
  omega

theorem good_start : Good start := by
  constructor <;> decide

theorem good_step {s t : State} {op : Op} (g : Good s) (h : step s op = some t) : Good t := by
  have hT : T0 = 1073000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  have hV : V0 = 30000000000 := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := g
  cases op with
  | buy l =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨h0, h1, h2⟩ := hc
      injection h with h; subst h
      have hlt : buyCoins s l < s.vTok := coinsFor_lt (by omega) (by omega)
      have hk : s.vSol * s.vTok ≤ (s.vSol + net l) * (s.vTok - buyCoins s l) := buy_curve ..
      have hp := parts (fee l)
      have hn := net_fee l
      constructor
      · exact Nat.le_trans g1 (Nat.le_add_right ..)
      · dsimp only; omega
      · exact h2
      · exact Nat.le_trans g4 hk
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · cases h
  | sell c =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨h0, h1, h2, h3⟩ := hc
      injection h with h; subst h
      have hl := sell_leaves ⟨g1, g2, g3, g4, g5, g6, g7⟩ h2
      have hk := sell_curve s.vSol s.vTok c
      have hp := parts (fee (solFor s.vSol s.vTok c))
      have hn := net_fee (solFor s.vSol s.vTok c)
      unfold State.out at h1
      constructor
      · dsimp only; omega
      · exact h2
      · dsimp only; omega
      · exact Nat.le_trans g4 hk
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · cases h
  | claimCreator =>
    simp only [step] at h
    split at h
    · injection h with h; subst h; exact ⟨g1, g2, g3, g4, by dsimp only; omega, g6, g7⟩
    · cases h
  | claimPad =>
    simp only [step] at h
    split at h
    · injection h with h; subst h; exact ⟨g1, g2, g3, g4, by dsimp only; omega, g6, g7⟩
    · cases h
  | giftSol l =>
    simp only [step] at h
    injection h with h; subst h; exact ⟨g1, g2, g3, g4, by dsimp only; omega, g6, g7⟩
  | giftCoins c =>
    simp only [step] at h
    split at h
    · rename_i hc; unfold State.out at hc; injection h with h; subst h; exact ⟨g1, g2, g3, g4, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · cases h

theorem good {s : State} (r : Reachable s) : Good s := by
  induction r with
  | start => exact good_start
  | step _ _ h ih => exact good_step ih h

/-! ## What we promise -/

/-- **1. Fixed supply.** Whatever happened, the coins in the vault and in people's wallets are exactly 1,000,000,000. -/
theorem supply_fixed {s : State} (r : Reachable s) : s.vault + s.out = SUPPLY := by
  have := (good r).vaultMax; unfold State.out; omega

/-- **2. Everybody can always sell.** After any history, any holder can sell any amount that is in people's wallets,
all of it at once included: the curve does not refuse, and it has the SOL. -/
theorem can_always_sell {s : State} (r : Reachable s) {c : Nat} (h0 : 0 < c) (h : c ≤ s.out) :
    ∃ t, step s (.sell c) = some t ∧ s.sol = t.sol + net (solFor s.vSol s.vTok c) := by
  have g := good r
  have g2 := g.vTokHigh; have g5 := g.covered; have g6 := g.coins; have g7 := g.vaultMax
  have hT : s.vTok + c ≤ T0 := by
    unfold State.out at h
    have : SUPPLY ≤ T0 := by decide
    omega
  have hl := sell_leaves g hT
  have hn := net_fee (solFor s.vSol s.vTok c)
  have hs : net (solFor s.vSol s.vTok c) ≤ s.sol := by omega
  refine ⟨_, by simp only [step]; exact ite_eq_left ⟨h0, h, hT, hs⟩, ?_⟩
  dsimp only; omega

/-- **3. Nobody can take the money out.** An instruction that lowers the curve's SOL is a sale, which pays the formula's
price for the coins that came back, or a payout of fees already earned. -/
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

/-- After any history the fees are covered on top of what the holders are owed: paying them never touches the holders' SOL. -/
theorem fees_are_extra {s : State} (r : Reachable s) :
    (s.vSol - V0) + s.creatorFees + s.padFees ≤ s.sol := (good r).covered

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

/-- The promises are not empty: a buy of 1 SOL on a new coin goes through. -/
example : ∃ t, step start (.buy 1000000000) = some t ∧ 0 < t.out := by
  refine ⟨_, by simp only [step]; exact ite_eq_left (by decide), by decide⟩

#print axioms supply_fixed
#print axioms can_always_sell
#print axioms only_sales_and_fees
#print axioms fees_are_extra
#print axioms buy_split
#print axioms sell_split

end Launch.Rules
