/-
  The rules of the pool, in plain natural numbers, and what follows from them for every possible history of trades.

  One coin, one pool. It opens with SOL and coins that are really there, and trades them for each other with the formula
  `x · y = k`. Nobody can take the liquidity out: the only ways that SOL leaves the pool are a sale and the two fixed
  fee shares. There is no operator.
-/
namespace Pool.Rules

/-- All coins there will ever be, with 6 decimals: 1,000,000,000. -/
def SUPPLY : Nat := 1000000000000000

/-- The fee is 1 % of the SOL side of a trade. -/
def fee (sol : Nat) : Nat := sol / 100
/-- One fifth of the fee is for the platform, the rest for the coin's creator. -/
def padPart (f : Nat) : Nat := f / 5
def creatorPart (f : Nat) : Nat := f - padPart f

/-- Coins that a buyer gets for `sol` (after the fee). -/
def coinsFor (rSol rTok sol : Nat) : Nat := sol * rTok / (rSol + sol)
/-- SOL that `coins` are worth when they are sold (before the fee). -/
def solFor (rSol rTok coins : Nat) : Nat := coins * rSol / (rTok + coins)

structure State where
  /-- the two sides of the formula: SOL and coins that are in the pool -/
  rSol : Nat
  rTok : Nat
  /-- fees that wait for the creator and for the platform -/
  creatorFees : Nat
  padFees : Nat
  /-- SOL in the pool account above its deposit, and coins in the vault -/
  sol : Nat
  vault : Nat

/-- A new pool with `l` lamports and `n` coins in it. -/
def opened (l n : Nat) : State := ⟨l, n, 0, 0, l, n⟩

/-- Coins in people's wallets. -/
def State.out (s : State) : Nat := SUPPLY - s.vault

inductive Op where
  | buy (lamports : Nat)
  | sell (coins : Nat)
  | claimCreator
  | claimPad
  /-- anybody may send SOL to the pool account or coins to the vault without the program -/
  | giftSol (lamports : Nat)
  | giftCoins (coins : Nat)

def net (sol : Nat) : Nat := sol - fee sol

def buyCoins (s : State) (l : Nat) : Nat := coinsFor s.rSol s.rTok (net l)

/-- What the program does with an instruction; `none` = refused, nothing changes. -/
def step (s : State) : Op → Option State
  | .buy l =>
    if 0 < l ∧ 0 < buyCoins s l then
      some { rSol := s.rSol + net l, rTok := s.rTok - buyCoins s l,
             creatorFees := s.creatorFees + creatorPart (fee l), padFees := s.padFees + padPart (fee l),
             sol := s.sol + l, vault := s.vault - buyCoins s l }
    else none
  | .sell c =>
    if 0 < c ∧ c ≤ s.out ∧ s.rTok + c ≤ SUPPLY ∧ net (solFor s.rSol s.rTok c) ≤ s.sol then
      some { rSol := s.rSol - solFor s.rSol s.rTok c, rTok := s.rTok + c,
             creatorFees := s.creatorFees + creatorPart (fee (solFor s.rSol s.rTok c)),
             padFees := s.padFees + padPart (fee (solFor s.rSol s.rTok c)),
             sol := s.sol - net (solFor s.rSol s.rTok c), vault := s.vault + c }
    else none
  | .claimCreator =>
    if s.creatorFees ≤ s.sol then some { s with creatorFees := 0, sol := s.sol - s.creatorFees } else none
  | .claimPad =>
    if s.padFees ≤ s.sol then some { s with padFees := 0, sol := s.sol - s.padFees } else none
  | .giftSol l => some { s with sol := s.sol + l }
  | .giftCoins c => if c ≤ s.out then some { s with vault := s.vault + c } else none

/-- Any number of instructions, in any order. -/
inductive Steps (s : State) : State → Prop
  | none : Steps s s
  | next {t u : State} (op : Op) : Steps s t → step t op = some u → Steps s u

/-- A pool opens with some SOL, some coins, and not more coins than there are. -/
def Start (l n : Nat) : Prop := 0 < l ∧ 0 < n ∧ n ≤ SUPPLY

/-- What is always true. -/
structure Good (s : State) : Prop where
  solPos : 0 < s.rSol
  tokPos : 0 < s.rTok
  /-- the SOL covers the formula's side and every fee -/
  covered : s.rSol + s.creatorFees + s.padFees ≤ s.sol
  /-- the coins of the formula's side are in the vault -/
  coins : s.rTok ≤ s.vault
  vaultMax : s.vault ≤ SUPPLY

theorem fee_le (x : Nat) : fee x ≤ x := Nat.div_le_self ..
theorem parts (f : Nat) : creatorPart f + padPart f = f := by
  unfold creatorPart padPart; have := Nat.div_le_self f 5; omega
theorem net_fee (x : Nat) : net x + fee x = x := by unfold net; have := fee_le x; omega

theorem coinsFor_lt {v t x : Nat} (hv : 0 < v) (ht : 0 < t) : coinsFor v t x < t := by
  unfold coinsFor
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_comm t]; exact Nat.mul_lt_mul_of_pos_right (by omega) ht

/-- **The exit never closes.** A sale of any size pays less than the SOL that is in the pool. -/
theorem solFor_lt {v t c : Nat} (hv : 0 < v) (ht : 0 < t) : solFor v t c < v := by
  unfold solFor
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_comm v]; exact Nat.mul_lt_mul_of_pos_right (by omega) hv

/-- Buying does not lower `rSol * rTok`. -/
theorem buy_product (v t x : Nat) : v * t ≤ (v + x) * (t - coinsFor v t x) := by
  unfold coinsFor
  have h : x * t / (v + x) * (v + x) ≤ x * t := Nat.div_mul_le_self ..
  rw [Nat.mul_sub_left_distrib, Nat.add_mul]
  rw [Nat.mul_comm (v + x) (x * t / (v + x))]; omega

/-- Selling does not lower `rSol * rTok`. -/
theorem sell_product (v t c : Nat) : v * t ≤ (v - solFor v t c) * (t + c) := by
  unfold solFor
  have h : c * v / (t + c) * (t + c) ≤ c * v := Nat.div_mul_le_self ..
  rw [Nat.mul_sub_right_distrib, Nat.mul_add, Nat.mul_comm v c]; omega

theorem good_opened {l n : Nat} (h : Start l n) : Good (opened l n) :=
  ⟨h.1, h.2.1, Nat.le_refl _, Nat.le_refl _, h.2.2⟩

theorem good_step {s t : State} {op : Op} (g : Good s) (h : step s op = some t) : Good t := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  cases op with
  | buy l =>
    simp only [step] at h
    split at h
    · injection h with h; subst h
      have hlt : buyCoins s l < s.rTok := coinsFor_lt g1 g2
      have hp := parts (fee l)
      have hn := net_fee l
      constructor <;> dsimp only <;> omega
    · cases h
  | sell c =>
    simp only [step] at h
    split at h
    · rename_i hc
      obtain ⟨_, h1, _, _⟩ := hc
      injection h with h; subst h
      have hl : solFor s.rSol s.rTok c < s.rSol := solFor_lt g1 g2
      have hp := parts (fee (solFor s.rSol s.rTok c))
      have hn := net_fee (solFor s.rSol s.rTok c)
      unfold State.out at h1
      constructor <;> dsimp only <;> omega
    · cases h
  | claimCreator =>
    simp only [step] at h
    split at h
    · injection h with h; subst h; exact ⟨g1, g2, by dsimp only; omega, g4, g5⟩
    · cases h
  | claimPad =>
    simp only [step] at h
    split at h
    · injection h with h; subst h; exact ⟨g1, g2, by dsimp only; omega, g4, g5⟩
    · cases h
  | giftSol l =>
    simp only [step] at h
    injection h with h; subst h; exact ⟨g1, g2, by dsimp only; omega, g4, g5⟩
  | giftCoins c =>
    simp only [step] at h
    split at h
    · rename_i hc; unfold State.out at hc; injection h with h; subst h
      exact ⟨g1, g2, g3, by dsimp only; omega, by dsimp only; omega⟩
    · cases h

theorem good_steps {s t : State} (g : Good s) (h : Steps s t) : Good t := by
  induction h with
  | none => exact g
  | next _ _ e ih => exact good_step ih e

/-- One instruction never lowers `rSol * rTok`. -/
theorem product_step {s t : State} {op : Op} (h : step s op = some t) : s.rSol * s.rTok ≤ t.rSol * t.rTok := by
  cases op <;> simp only [step] at h <;> (try split at h) <;> (try cases h)
  · exact buy_product ..
  · exact sell_product ..
  all_goals exact Nat.le_refl _

/-! ## What the pool promises, after any history -/

/-- **1. Fixed supply.** The coins in the vault and in people's wallets are exactly 1,000,000,000. -/
theorem supply_fixed {l n : Nat} {s : State} (o : Start l n) (r : Steps (opened l n) s) : s.vault + s.out = SUPPLY := by
  have := (good_steps (good_opened o) r).vaultMax; unfold State.out; omega

/-- **2. Everybody can always sell.** Any holder can sell any amount that is in people's wallets, all of it at once
included: the pool does not refuse, and it has the SOL. -/
theorem can_always_sell {l n : Nat} {s : State} (o : Start l n) (r : Steps (opened l n) s) {c : Nat} (h0 : 0 < c) (h : c ≤ s.out) :
    ∃ t, step s (.sell c) = some t ∧ s.sol = t.sol + net (solFor s.rSol s.rTok c) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := good_steps (good_opened o) r
  have hl : solFor s.rSol s.rTok c < s.rSol := solFor_lt g1 g2
  have hn := net_fee (solFor s.rSol s.rTok c)
  have hs : net (solFor s.rSol s.rTok c) ≤ s.sol := by omega
  have hT : s.rTok + c ≤ SUPPLY := by unfold State.out at h; omega
  refine ⟨_, by simp only [step]; exact ite_eq_left ⟨h0, h, hT, hs⟩, ?_⟩
  dsimp only; omega

/-- **3. Nobody can take the money out.** An instruction that lowers the pool's SOL is a sale, which pays the formula's
price for the coins that came back, or a payout of fees already earned. -/
theorem only_sales_and_fees {s t : State} {op : Op} (h : step s op = some t) (less : t.sol < s.sol) :
    (∃ c, op = .sell c ∧ t.vault = s.vault + c ∧ s.sol = t.sol + net (solFor s.rSol s.rTok c)) ∨
    (op = .claimCreator ∧ s.sol = t.sol + s.creatorFees) ∨
    (op = .claimPad ∧ s.sol = t.sol + s.padFees) := by
  cases op <;> simp only [step] at h <;> (try split at h) <;> (try cases h) <;> simp only at less ⊢
  · omega
  · rename_i c hc; left; exact ⟨c, rfl, rfl, by omega⟩
  · rename_i hc; right; left; exact ⟨trivial, by omega⟩
  · rename_i hc; right; right; exact ⟨trivial, by omega⟩
  all_goals omega

/-- **4. The liquidity stays.** Over any stretch of time `rSol * rTok` never goes down. -/
theorem liquidity_stays {s t : State} (h : Steps s t) : s.rSol * s.rTok ≤ t.rSol * t.rTok := by
  induction h with
  | none => exact Nat.le_refl _
  | next _ _ e ih => exact Nat.le_trans ih (product_step e)

/-- So there is a floor under the pool's SOL that no history can break: with `l` lamports and `n` coins at the start,
at least the share `n / SUPPLY` of `l` stays, even if every coin in the world is sold into the pool. Fees come on top. -/
theorem floor {l n : Nat} {s : State} (o : Start l n) (r : Steps (opened l n) s) :
    l * n ≤ s.rSol * SUPPLY ∧ s.rSol + s.creatorFees + s.padFees ≤ s.sol := by
  have g := good_steps (good_opened o) r
  exact ⟨Nat.le_trans (liquidity_stays r) (Nat.mul_le_mul_left _ (Nat.le_trans g.coins g.vaultMax)), g.covered⟩

/-- **5. The split is fixed.** A buy adds 1 % of the SOL to the fees: a fifth of it to the platform, the rest to the creator. -/
theorem buy_split {s t : State} {l : Nat} (h : step s (.buy l) = some t) :
    t.padFees = s.padFees + l / 100 / 5 ∧ t.creatorFees = s.creatorFees + (l / 100 - l / 100 / 5) := by
  simp only [step] at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · cases h

/-- The same for a sale. -/
theorem sell_split {s t : State} {c : Nat} (h : step s (.sell c) = some t) :
    let x := solFor s.rSol s.rTok c
    t.padFees = s.padFees + x / 100 / 5 ∧ t.creatorFees = s.creatorFees + (x / 100 - x / 100 / 5) := by
  simp only [step] at h
  split at h
  · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · cases h

end Pool.Rules
