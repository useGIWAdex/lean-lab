/- What the chain shows about a coin, and the same thing as a `State` of `Promises/Rules.lean`. -/
import Promises.Whole.Pay
import Promises.Patient
open LeanSVM LeanSVM.Verify Promises.Rules
namespace Promises.Whole

/-- The stage, as the program writes it into the account at 2. -/
def stageByte : Bool → UInt8
  | false => 1
  | true => 0

theorem quoteBuy_state {a b d e c : UInt64} {q : Program.Quote} {s t : SvmState}
    (run : Program.quoteBuy a b d e c s = .ok q t) : t = s := by
  unfold Program.quoteBuy at run
  obtain ⟨_, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨g, s₁, h, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨_, rfl⟩ := SymExec.step_final run
  exact ((Math.mulDiv64_ok_iff ..).mp h).2.2

theorem quoteSell_state {a b d e c : UInt64} {q : Program.Quote} {s t : SvmState}
    (run : Program.quoteSell a b d e c s = .ok q t) : t = s := by
  unfold Program.quoteSell at run
  obtain ⟨_, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨g, s₁, h, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨_, rfl⟩ := SymExec.step_final run
  exact ((Math.mulDiv64_ok_iff ..).mp h).2.2

/-- The choice at 3: how the coin grows. -/
def gradByte : Grows → UInt8
  | .never => 0
  | .curve => 1
  | .goal => 2

theorem gap_word {g : Grows} {p : Bool} (n : ¬ (p = false ∧ g = .goal)) : ((stageByte p).toUInt64 * Program.gapCoins).toNat = gapTok g p := by
  cases g <;> cases p <;> first | decide | exact absurd ⟨rfl, rfl⟩ n
theorem least_word {g : Grows} {p : Bool} (n : ¬ (p = false ∧ g = .goal)) : (Program.leastOf (stageByte p) (gradByte g)).toNat = minTok g p := by
  cases g <;> cases p <;> first | decide | exact absurd ⟨rfl, rfl⟩ n
theorem early_bytes (g : Grows) (p : Bool) : Program.isEarly (stageByte p) (gradByte g) = decide (p = false ∧ g = .goal) := by
  cases g <;> cases p <;> rfl

theorem anyBuy_state {st gr : UInt8} {v0 b vSol vTok l : UInt64} {q : Program.Quote} {s t : SvmState}
    (run : Program.anyBuy st gr v0 b vSol vTok l s = .ok q t) : t = s := by
  unfold Program.anyBuy at run
  split at run
  · unfold Program.goalBuy at run
    obtain ⟨_, _, h, rest⟩ := (bind_ok_iff ..).mp run
    clear run
    obtain ⟨_, _, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h
    have run := rest
    clear rest
    obtain ⟨_, run⟩ := SymExec.step_checkedSub64 run
    obtain ⟨_, run⟩ := SymExec.step_require run
    obtain ⟨_, run⟩ := SymExec.step_require run
    obtain ⟨_, run⟩ := SymExec.step_checkedAdd64 run
    exact (SymExec.step_final run).2
  · exact quoteBuy_state run
theorem anySell_state {st gr : UInt8} {v0 b vSol vTok l : UInt64} {q : Program.Quote} {s t : SvmState}
    (run : Program.anySell st gr v0 b vSol vTok l s = .ok q t) : t = s := by
  unfold Program.anySell at run
  split at run
  · unfold Program.goalSell at run
    obtain ⟨_, _, h, rest⟩ := (bind_ok_iff ..).mp run
    clear run
    obtain ⟨_, _, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h
    have run := rest
    clear rest
    obtain ⟨_, _, h, rest⟩ := (bind_ok_iff ..).mp run
    clear run
    obtain ⟨_, _, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h
    have run := rest
    clear rest
    obtain ⟨_, run⟩ := SymExec.step_require run
    obtain ⟨_, run⟩ := SymExec.step_checkedAdd64 run
    obtain ⟨_, run⟩ := SymExec.step_require run
    obtain ⟨_, run⟩ := SymExec.step_checkedSub64 run
    exact (SymExec.step_final run).2
  · exact quoteSell_state run

/-- A buy in the program, of a coin of any kind and in any stage, is the buy of the rules. -/
theorem anyBuy_is_the_rule {s : State} (g : Good s) {v0 b vSol vTok l : UInt64} {q : Program.Quote} {σ τ : SvmState}
    (room : 8 ≤ σ.stackSp.toNat) (hv : v0.toNat = s.cfg.v0) (hb : b.toNat = s.cfg.feeBps) (hS : vSol.toNat = s.vSol) (hT : vTok.toNat = s.vTok)
    (run : Program.anyBuy (stageByte s.pool) (gradByte s.cfg.graduates) v0 b vSol vTok l σ = .ok q τ) :
    τ = σ ∧
    q.vSol.toNat = s.vSol + net (bpsNow s) l.toNat ∧ q.vTok.toNat = s.vTok - buyCoins s l.toNat ∧ q.out.toNat = buyCoins s l.toNat ∧
    0 < buyCoins s l.toNat ∧ buyCoins s l.toNat ≤ s.vTok ∧ minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l.toNat ∧
    q.creator.toNat = creatorPart (fee (bpsNow s) l.toNat) ∧ q.pad.toNat = padPart (fee (bpsNow s) l.toNat) := by
  unfold Program.anyBuy at run
  rw [early_bytes] at run
  by_cases e : s.early
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = true from decide_eq_true e] at run
    simp only [↓reduceIte] at run
    have bc : buyCoins s l.toNat = l.toNat * s.cfg.rate := ite_eq_left e
    have bn : bpsNow s = 0 := ite_eq_left e
    have least := (early_gaps e).2.2
    unfold Program.goalBuy at run
    obtain ⟨coins, σ₁, h, rest⟩ := (bind_ok_iff ..).mp run
    clear run
    obtain ⟨pos, hq, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h
    obtain ⟨hsub, run⟩ := SymExec.step_checkedSub64 rest
    obtain ⟨hpos, run⟩ := SymExec.step_require run
    obtain ⟨hleast, run⟩ := SymExec.step_require run
    obtain ⟨hadd, run⟩ := SymExec.step_checkedAdd64 run
    obtain ⟨rfl, rfl⟩ := SymExec.step_final run
    have hH : Program.half.toNat = HALF := by decide
    have r := rate_goal g.ok e.2
    have hc : coins.toNat = buyCoins s l.toNat := by
      rw [hv] at hq pos
      rw [hq, hH, bc, ← r, Nat.mul_left_comm, Nat.mul_div_cancel_left _ pos]
    have a := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hpos)
    have d := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hleast)
    have sb : (vTok - coins).toNat = s.vTok - buyCoins s l.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub), hT, hc]
    rw [sb, hH] at d
    have e0 : (0 : UInt64).toNat = 0 := rfl
    refine ⟨rfl, ?_, sb, hc, by omega, by omega, by rw [least]; exact d, ?_, ?_⟩
    · show (vSol + l).toNat = _
      rw [u64_add_toNat_noWrap hadd, hS, bn]; simp [net, fee]
    · rw [bn]; simp [fee, creatorPart, padPart]
    · rw [bn]; simp [fee, padPart]
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = false from decide_eq_false e] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    have bc : buyCoins s l.toNat = coinsFor s.vSol s.vTok (net (bpsNow s) l.toNat) := ite_eq_right e
    have bn : bpsNow s = b.toNat := (ite_eq_right e).trans hb.symm
    have rule := Matches.quoteBuy_is_the_rule room (by rw [hb]; exact g.ok.fee) run
    dsimp only at rule
    rw [hS, hT, least_word e, ← bn, ← bc] at rule
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := rule
    exact ⟨quoteBuy_state run, x1, x2, x3, x4, x5, x2 ▸ x6, x7, x8⟩

/-- A sale in the program, of a coin of any kind and in any stage, is the sale of the rules. -/
theorem anySell_is_the_rule {s : State} (g : Good s) {v0 b vSol vTok c : UInt64} {q : Program.Quote} {σ τ : SvmState}
    (room : 8 ≤ σ.stackSp.toNat) (hv : v0.toNat = s.cfg.v0) (hb : b.toNat = s.cfg.feeBps) (hS : vSol.toNat = s.vSol) (hT : vTok.toNat = s.vTok)
    (run : Program.anySell (stageByte s.pool) (gradByte s.cfg.graduates) v0 b vSol vTok c σ = .ok q τ) :
    τ = σ ∧ Rules.Whole s c.toNat ∧
    q.vSol.toNat = s.vSol - worth s c.toNat ∧ worth s c.toNat ≤ s.vSol ∧ q.vTok.toNat = s.vTok + c.toNat ∧
    s.vTok + c.toNat ≤ SUPPLY + gapTok s.cfg.graduates s.pool ∧ q.out.toNat = pays s c.toNat ∧
    q.creator.toNat = creatorPart (fee (bpsNow s) (worth s c.toNat)) ∧ q.pad.toNat = padPart (fee (bpsNow s) (worth s c.toNat)) := by
  unfold Program.anySell at run
  rw [early_bytes] at run
  by_cases e : s.early
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = true from decide_eq_true e] at run
    simp only [↓reduceIte] at run
    have wc : worth s c.toNat = c.toNat / s.cfg.rate := ite_eq_left e
    have bn : bpsNow s = 0 := ite_eq_left e
    unfold Program.goalSell at run
    obtain ⟨back, σ₁, h, rest⟩ := (bind_ok_iff ..).mp run
    clear run
    obtain ⟨_, hq, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h
    obtain ⟨same, σ₁, h', rest'⟩ := (bind_ok_iff ..).mp rest
    clear rest
    obtain ⟨pos, hq', rfl⟩ := (Math.mulDiv64_ok_iff ..).mp h'
    obtain ⟨hsame, run⟩ := SymExec.step_require rest'
    obtain ⟨hadd, run⟩ := SymExec.step_checkedAdd64 run
    obtain ⟨hmax, run⟩ := SymExec.step_require run
    obtain ⟨hsub, run⟩ := SymExec.step_checkedSub64 run
    obtain ⟨rfl, rfl⟩ := SymExec.step_final run
    have hH : Program.half.toNat = HALF := by decide
    have hM : Program.supply.toNat = SUPPLY := by decide
    have r := rate_goal g.ok e.2
    have rp := rate_pos g.ok e.2
    rw [hv] at pos hq hq'
    have bk : back.toNat = worth s c.toNat := by
      rw [hq, hH, wc, ← r, Nat.mul_comm c.toNat, Nat.mul_div_mul_left _ _ pos]
    have sm : same.toNat = back.toNat * s.cfg.rate := by
      rw [hq', hH, ← r, Nat.mul_left_comm, Nat.mul_div_cancel_left _ pos]
    have eq : back.toNat * s.cfg.rate = c.toNat := by rw [← sm, eq_of_beq hsame]
    have vt : (vTok + c).toNat = s.vTok + c.toNat := by rw [u64_add_toNat_noWrap hadd, hT]
    have mx := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hmax)
    rw [vt, hM] at mx
    refine ⟨rfl, fun _ => by rw [← eq]; exact Nat.mul_mod_left .., ?_, by rw [← bk, ← hS]; exact hsub, vt, by rw [(early_gaps e).2.1]; exact mx, ?_, ?_, ?_⟩
    · show (vSol - back).toNat = _
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub), hS, bk]
    · show back.toNat = _
      unfold pays; rw [bn, bk]; simp [net, fee]
    · rw [bn]; simp [fee, creatorPart, padPart]
    · rw [bn]; simp [fee, padPart]
  · rw [show decide (s.pool = false ∧ s.cfg.graduates = .goal) = false from decide_eq_false e] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    have wc : worth s c.toNat = solFor s.vSol s.vTok c.toNat := ite_eq_right e
    have bn : bpsNow s = b.toNat := (ite_eq_right e).trans hb.symm
    have rule := Matches.quoteSell_is_the_rule room (by rw [gap_word e]; exact gapTok_le _ _) (by rw [hb]; exact g.ok.fee) run
    dsimp only at rule
    rw [hS, hT, gap_word e, ← bn, ← wc] at rule
    obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := rule
    exact ⟨quoteSell_state run, fun h => absurd h e, x1, x2, x3, x4, x5, x6, x7⟩

/-- What the account's data says besides the four numbers of the formula: the stage, the creator's choices, and the held coins. -/
structure More (d : ByteArray) (pool : Bool) (k : Choices) (held taken : Nat) : Prop where
  stage : byteArrayRead d 2 = stageByte pool
  graduates : byteArrayRead d 3 = gradByte k.graduates
  fee : (byteArrayReadU64 d 136).toNat = k.feeBps
  cliff : (byteArrayReadU64 d 144).toNat = k.cliff
  stop : (byteArrayReadU64 d 152).toNat = k.stop
  held : (byteArrayReadU64 d 160).toNat = held
  taken : (byteArrayReadU64 d 168).toNat = taken
  v0 : (byteArrayReadU64 d 176).toNat = k.v0
  /-- the vault is not the creator's own account; `launch` lists both, as two different ones -/
  apart : byteArrayReadPubkey d 40 ≠ byteArrayReadPubkey d 72

/-- The curve account `k` and its vault on chain `c` hold the numbers of `s`.
`rent` is the deposit the curve account was opened with; it is not part of the coin's money. -/
structure Shows (c : Chain) (progId k : Pubkey) (rent : Nat) (s : State) : Prop where
  rentPos : 0 < rent
  more : ∀ a, c.accts k = some a → More a.data s.pool s.cfg s.held s.taken
  curve : ∃ a, c.accts k = some a ∧ a.owner = progId ∧ a.data.size = 216 ∧ byteArrayRead a.data 0 = 1 ∧
    (byteArrayReadU64 a.data 104).toNat = s.vSol ∧ (byteArrayReadU64 a.data 112).toNat = s.vTok ∧
    (byteArrayReadU64 a.data 120).toNat = s.creatorFees ∧ (byteArrayReadU64 a.data 128).toNat = s.padFees ∧
    a.lamports.toNat = rent + s.sol ∧
    ∃ v, c.accts (byteArrayReadPubkey a.data 40) = some v ∧ v.data.size = 165 ∧ v.splAmount.toNat = s.vault

/-- What the account notes for the creator's patience. -/
structure Marks (d : ByteArray) (m : Mark) : Prop where
  on : (byteArrayReadU64 d 184).toNat = if m.on then 1 else 0
  topSol : (byteArrayReadU64 d 192).toNat = m.topSol
  topTok : (byteArrayReadU64 d 200).toNat = m.topTok
  since : (byteArrayReadU64 d 208).toNat = m.since

/-- The curve account `k` on chain `c` notes `m`. -/
def Notes (c : Chain) (k : Pubkey) (m : Mark) : Prop := ∀ a, c.accts k = some a → Marks a.data m

/-- The network's clock as the program reads it for the note: no date, no time. -/
def seen (t : UInt64) : Nat := if t ≤ Program.maxDate then t.toNat else 0

/-- `a` is an account of the token program that holds the coin `mint`. -/
def Holds (mint : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ byteArrayReadPubkey a.data 0 = mint

/-- What the token program itself keeps true of a coin of which `SUPPLY` exist and nobody can make more
(`launch` checks both): two different accounts never hold more than that together, and an account of a coin that
is not wrapped SOL is not marked as wrapped SOL. This program relies on this; it does not prove it. -/
structure CoinFacts (c : Chain) (mint : Pubkey) : Prop where
  cap : ∀ k₁ k₂ a₁ a₂, k₁ ≠ k₂ → c.accts k₁ = some a₁ → c.accts k₂ = some a₂ → Holds mint a₁ → Holds mint a₂ →
    a₁.splAmount.toNat + a₂.splAmount.toNat ≤ SUPPLY
  plain : ∀ k a, c.accts k = some a → Holds mint a → a.splIsNative = 0

/-- `CoinFacts` for the coin of the curve at `k` (its mint is written in the curve account, at 8). -/
def Coin (c : Chain) (k : Pubkey) : Prop := CoinFacts c (byteArrayReadPubkey (c.acctOrEmpty k).data 8)

theorem u64_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 8 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU64 x o = byteArrayReadU64 y o := by
  unfold byteArrayReadU64 byteArrayReadU32
  rw [h o (by omega) (by omega), h (o+1) (by omega) (by omega), h (o+2) (by omega) (by omega), h (o+3) (by omega) (by omega),
    h (o+4) (by omega) (by omega), h (o+5) (by omega) (by omega), h (o+6) (by omega) (by omega), h (o+7) (by omega) (by omega)]

theorem u32_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 4 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadU32 x o = byteArrayReadU32 y o := by
  unfold byteArrayReadU32
  rw [h o (by omega) (by omega), h (o+1) (by omega) (by omega), h (o+2) (by omega) (by omega), h (o+3) (by omega) (by omega)]

theorem pubkey_same {x y : ByteArray} {o : Nat} (h : ∀ i, o ≤ i → i < o + 32 → byteArrayRead x i = byteArrayRead y i) :
    byteArrayReadPubkey x o = byteArrayReadPubkey y o := by
  unfold byteArrayReadPubkey
  rw [u64_same fun i _ _ => h i (by omega) (by omega), u64_same fun i _ _ => h i (by omega) (by omega),
    u64_same fun i _ _ => h i (by omega) (by omega), u64_same fun i _ _ => h i (by omega) (by omega)]

/-- Equal bytes, equal facts. -/
theorem More.same {x y : ByteArray} {p : Bool} {k : Choices} {h t : Nat} (m : More y p k h t)
    (e : ∀ i, i < 184 → (i < 104 ∨ 136 ≤ i) → byteArrayRead x i = byteArrayRead y i) : More x p k h t where
  stage := (e 2 (by omega) (by omega)).trans m.stage
  graduates := (e 3 (by omega) (by omega)).trans m.graduates
  fee := by rw [u64_same fun i _ _ => e i (by omega) (by omega)]; exact m.fee
  cliff := by rw [u64_same fun i _ _ => e i (by omega) (by omega)]; exact m.cliff
  stop := by rw [u64_same fun i _ _ => e i (by omega) (by omega)]; exact m.stop
  held := by rw [u64_same fun i _ _ => e i (by omega) (by omega)]; exact m.held
  taken := by rw [u64_same fun i _ _ => e i (by omega) (by omega)]; exact m.taken
  v0 := by rw [u64_same fun i _ _ => e i (by omega) (by omega)]; exact m.v0
  apart := by rw [pubkey_same fun i _ _ => e i (by omega) (by omega), pubkey_same fun i _ _ => e i (by omega) (by omega)]; exact m.apart

/-- A word of an account's data, read from the program's memory. -/
theorem word_of_bytes {m : SvmState} {p : Ptr} {d : ByteArray} {o : Nat} (fit : o + 8 ≤ d.size) (nw : p.toNat + o + 8 ≤ 2 ^ 64)
    (bytes : ∀ i, i < d.size → m.mem (p + UInt64.ofNat i) = byteArrayRead d i) :
    m.readU64 (p + UInt64.ofNat o) = byteArrayReadU64 d o := by
  rw [← byteArrayReadU64_readByteArray m p d.size o fit nw]
  apply u64_same
  intro i _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact bytes i (by omega)

/-- An address inside an account's data, read from the program's memory. -/
theorem address_of_bytes {m : SvmState} {p : Ptr} {d : ByteArray} {o : Nat} (fit : o + 32 ≤ d.size) (nw : p.toNat + d.size < 2 ^ 64)
    (bytes : ∀ i, i < d.size → m.mem (p + UInt64.ofNat i) = byteArrayRead d i) :
    readPubkey m (p + UInt64.ofNat o) = byteArrayReadPubkey d o := by
  rw [← byteArrayReadPubkey_readByteArray m p d.size o fit nw]
  apply pubkey_same
  intro i _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact bytes i (by omega)

end Promises.Whole
