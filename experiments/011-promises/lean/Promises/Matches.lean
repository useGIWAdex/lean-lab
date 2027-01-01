/-
  The program's numbers are the numbers of the rules: whenever `quoteBuy` or `quoteSell` lets a trade
  through, the curve, the coins or SOL paid out and the fee shares are exactly those of `Rules.step`.
-/
import LeanSVM.Verify
import Promises.Program

open LeanSVM LeanSVM.Math LeanSVM.Verify

namespace Promises.Matches

open Promises.Program

/-- The program's fee, which can't overflow, is the fee of the rules. -/
theorem fee_is_the_rule (x b : UInt64) (hb : b.toNat ≤ 200) : (feeOf x b).toNat = Rules.fee b.toNat x.toNat := by
  have e : (10000 : UInt64).toNat = 10000 := rfl
  have q : (x / 10000).toNat = x.toNat / 10000 := by rw [UInt64.toNat_div, e]
  have r : (x % 10000).toNat = x.toNat % 10000 := by rw [UInt64.toNat_mod, e]
  have hx := x.toNat_lt
  have m1 := Nat.mul_le_mul_left (x.toNat / 10000) hb
  have m2 := Nat.mul_le_mul_left (x.toNat % 10000) hb
  have a : (x / 10000 * b).toNat = x.toNat / 10000 * b.toNat := by
    rw [UInt64.toNat_mul, q, Nat.mod_eq_of_lt (by omega)]
  have c : (x % 10000 * b / 10000).toNat = x.toNat % 10000 * b.toNat / 10000 := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, r, e, Nat.mod_eq_of_lt (by omega)]
  unfold feeOf Rules.fee
  rw [UInt64.toNat_add, a, c, Nat.mod_eq_of_lt (by omega)]
  have s : x.toNat * b.toNat = x.toNat % 10000 * b.toNat + 10000 * (x.toNat / 10000 * b.toNat) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  rw [s, Nat.add_mul_div_left _ _ (by omega : 0 < 10000)]
  omega

/-- The fee, its two shares and what is left, for a fee of 2 % at most. -/
theorem shares (x b : UInt64) (hb : b.toNat ≤ 200) :
    (x - feeOf x b).toNat = Rules.net b.toNat x.toNat ∧
    (feeOf x b / 5).toNat = Rules.padPart (Rules.fee b.toNat x.toNat) ∧
    (feeOf x b - feeOf x b / 5).toNat = Rules.creatorPart (Rules.fee b.toNat x.toNat) := by
  have f := fee_is_the_rule x b hb
  have le := Rules.fee_le hb x.toNat
  have p : (feeOf x b / 5).toNat = Rules.padPart (Rules.fee b.toNat x.toNat) := by rw [UInt64.toNat_div, f]; rfl
  have pl : Rules.padPart (Rules.fee b.toNat x.toNat) ≤ Rules.fee b.toNat x.toNat := Nat.div_le_self ..
  refine ⟨?_, p, ?_⟩
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), f]; rfl
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), f, p]; rfl

theorem quoteBuy_is_the_rule {vSol vTok least b l : UInt64} {q : Quote} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (hb : b.toNat ≤ 200) (run : quoteBuy vSol vTok least b l s = .ok q t) :
    let n := l.toNat
    let coins := Rules.coinsFor vSol.toNat vTok.toNat (Rules.net b.toNat n)
    q.vSol.toNat = vSol.toNat + Rules.net b.toNat n ∧
    q.vTok.toNat = vTok.toNat - coins ∧
    q.out.toNat = coins ∧ 0 < coins ∧ coins ≤ vTok.toNat ∧
    least.toNat ≤ q.vTok.toNat ∧
    q.creator.toNat = Rules.creatorPart (Rules.fee b.toNat n) ∧
    q.pad.toNat = Rules.padPart (Rules.fee b.toNat n) := by
  obtain ⟨hnet, h5, hcr⟩ := shares l b hb
  unfold quoteBuy at run
  obtain ⟨hadd, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨coins, s₁, _, _, hq, _, _, run⟩ := SymExec.step_mulDiv64 room run
  obtain ⟨hsub, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨hpos, run⟩ := SymExec.step_require run
  obtain ⟨hfloor, run⟩ := SymExec.step_require run
  obtain ⟨rfl, _⟩ := SymExec.step_final run
  have hv : (vSol + (l - feeOf l b)).toNat = vSol.toNat + Rules.net b.toNat l.toNat := by
    rw [u64_add_toNat_noWrap hadd, hnet]
  have hcoins : coins.toNat = Rules.coinsFor vSol.toNat vTok.toNat (Rules.net b.toNat l.toNat) := by
    rw [hq, hv, hnet]; rfl
  have hsub' : (vTok - coins).toNat = vTok.toNat - Rules.coinsFor vSol.toNat vTok.toNat (Rules.net b.toNat l.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub), hcoins]
  have hpos' : 0 < coins.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hpos)
  have hfloor' : least.toNat ≤ (vTok - coins).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hfloor)
  refine ⟨hv, hsub', hcoins, hcoins ▸ hpos', hcoins ▸ hsub, hfloor', hcr, h5⟩

theorem quoteSell_is_the_rule {vSol vTok gap b c : UInt64} {q : Quote} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (small : gap.toNat ≤ Rules.GAP) (hb : b.toNat ≤ 200) (run : quoteSell vSol vTok gap b c s = .ok q t) :
    let x := Rules.solFor vSol.toNat vTok.toNat c.toNat
    q.vSol.toNat = vSol.toNat - x ∧ x ≤ vSol.toNat ∧
    q.vTok.toNat = vTok.toNat + c.toNat ∧
    vTok.toNat + c.toNat ≤ Rules.SUPPLY + gap.toNat ∧
    q.out.toNat = Rules.net b.toNat x ∧
    q.creator.toNat = Rules.creatorPart (Rules.fee b.toNat x) ∧
    q.pad.toNat = Rules.padPart (Rules.fee b.toNat x) := by
  unfold quoteSell at run
  obtain ⟨hadd, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨hmax, run⟩ := SymExec.step_require run
  obtain ⟨g, s₁, _, _, hq, _, _, run⟩ := SymExec.step_mulDiv64 room run
  obtain ⟨hsub, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨rfl, _⟩ := SymExec.step_final run
  have hv : (vTok + c).toNat = vTok.toNat + c.toNat := u64_add_toNat_noWrap hadd
  have hg : g.toNat = Rules.solFor vSol.toNat vTok.toNat c.toNat := by rw [hq, hv]; rfl
  have hG : Rules.GAP = 73000000000000 := rfl
  have hS : supply.toNat = Rules.SUPPLY := by decide
  have hS' : Rules.SUPPLY = 1000000000000000 := rfl
  have sum : (supply + gap).toNat = Rules.SUPPLY + gap.toNat := by rw [u64_add_toNat_noWrap (by omega), hS]
  have hmax' : (vTok + c).toNat ≤ Rules.SUPPLY + gap.toNat := sum ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true hmax)
  obtain ⟨hnet, h5, hcr⟩ := shares g b hb
  dsimp only
  rw [← hg]
  exact ⟨UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub), hsub, hv, hv ▸ hmax', hnet, hcr, h5⟩

/-- If the program lets `coins` more out at the time `now`, everything taken so far stays within what has come free. -/
theorem mayTake_is_the_rule {cliff stop held taken coins now q : UInt64} {s t : SvmState} {k : Rules.Choices}
    (hc : k.cliff = cliff.toNat) (hs : k.stop = stop.toNat) (d : cliff.toNat ≤ stop.toNat)
    (run : mayTake cliff stop held taken coins now s = .ok q t) :
    t = s ∧ 0 < coins.toNat ∧ q.toNat = taken.toNat + coins.toNat ∧
    q.toNat ≤ Rules.free k held.toNat now.toNat := by
  unfold mayTake at run
  obtain ⟨h1, run⟩ := SymExec.step_require run
  obtain ⟨f, s₁, hf, rest⟩ := (bind_ok_iff ..).mp run
  clear run
  obtain ⟨pos, hq, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp hf
  obtain ⟨some_, run⟩ := SymExec.step_require rest
  obtain ⟨add, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨le, run⟩ := SymExec.step_require run
  obtain ⟨rfl, rfl⟩ := SymExec.step_final run
  have late : cliff.toNat ≤ now.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h1)
  have a := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true some_)
  have b := UInt64.le_iff_toNat_le.mp (of_decide_eq_true le)
  have e0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨rfl, by omega, u64_add_toNat_noWrap add, Nat.le_trans b ?_⟩
  unfold Rules.free
  rw [ite_eq_right (by omega), hq, hc, hs]
  by_cases early : now < stop
  · have early' := UInt64.lt_iff_toNat_lt.mp early
    rw [ite_eq_left early, ite_eq_left (show cliff < stop from UInt64.lt_iff_toNat_lt.mpr (by omega)),
      ite_eq_right (show ¬ stop.toNat ≤ now.toNat by omega),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr late), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr d)]
    exact Nat.le_refl _
  · have late' := mt UInt64.lt_iff_toNat_lt.mpr early
    rw [ite_eq_right early, ite_eq_left (show stop.toNat ≤ now.toNat by omega)]
    exact Nat.le_of_eq (Nat.mul_div_cancel _ pos)

end Promises.Matches
