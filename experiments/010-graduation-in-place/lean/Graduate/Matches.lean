/-
  The program's numbers are the numbers of the rules: whenever `quoteBuy` or `quoteSell` lets a trade
  through, the curve, the coins or SOL paid out and the fee shares are exactly those of `Rules.step`.
-/
import LeanSVM.Verify
import Graduate.Program

open LeanSVM LeanSVM.Math LeanSVM.Verify

namespace Graduate.Matches

open Graduate.Program

theorem quoteBuy_is_the_rule {vSol vTok least l : UInt64} {q : Quote} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (run : quoteBuy vSol vTok least l s = .ok q t) :
    let n := l.toNat
    let coins := Rules.coinsFor vSol.toNat vTok.toNat (Rules.net n)
    q.vSol.toNat = vSol.toNat + Rules.net n ∧
    q.vTok.toNat = vTok.toNat - coins ∧
    q.out.toNat = coins ∧ 0 < coins ∧ coins ≤ vTok.toNat ∧
    least.toNat ≤ q.vTok.toNat ∧
    q.creator.toNat = Rules.creatorPart (Rules.fee n) ∧
    q.pad.toNat = Rules.padPart (Rules.fee n) := by
  have h100 : (l / 100).toNat = l.toNat / 100 := by rw [UInt64.toNat_div]; rfl
  have hle : l.toNat / 100 ≤ l.toNat := Nat.div_le_self ..
  have hnet : (l - l / 100).toNat = Rules.net l.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h100]; rfl
  have h5 : (l / 100 / 5).toNat = Rules.padPart (Rules.fee l.toNat) := by
    rw [UInt64.toNat_div, h100]; rfl
  have h5le : l.toNat / 100 / 5 ≤ l.toNat / 100 := Nat.div_le_self ..
  have hcr : (l / 100 - l / 100 / 5).toNat = Rules.creatorPart (Rules.fee l.toNat) := by
    have h5' : (l / 100 / 5).toNat = l.toNat / 100 / 5 := h5
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h100, h5']; rfl
  unfold quoteBuy at run
  obtain ⟨hadd, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨coins, s₁, _, _, hq, _, _, run⟩ := SymExec.step_mulDiv64 room run
  obtain ⟨hsub, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨hpos, run⟩ := SymExec.step_require run
  obtain ⟨hfloor, run⟩ := SymExec.step_require run
  obtain ⟨rfl, _⟩ := SymExec.step_final run
  have hv : (vSol + (l - l / 100)).toNat = vSol.toNat + Rules.net l.toNat := by
    rw [u64_add_toNat_noWrap hadd, hnet]
  have hcoins : coins.toNat = Rules.coinsFor vSol.toNat vTok.toNat (Rules.net l.toNat) := by
    rw [hq, hv, hnet]; rfl
  have hsub' : (vTok - coins).toNat = vTok.toNat - Rules.coinsFor vSol.toNat vTok.toNat (Rules.net l.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub), hcoins]
  have hpos' : 0 < coins.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hpos)
  have hfloor' : least.toNat ≤ (vTok - coins).toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hfloor)
  refine ⟨hv, hsub', hcoins, hcoins ▸ hpos', hcoins ▸ hsub, hfloor', hcr, h5⟩

theorem quoteSell_is_the_rule {vSol vTok gap c : UInt64} {q : Quote} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (small : gap.toNat ≤ Rules.GAP) (run : quoteSell vSol vTok gap c s = .ok q t) :
    let x := Rules.solFor vSol.toNat vTok.toNat c.toNat
    q.vSol.toNat = vSol.toNat - x ∧ x ≤ vSol.toNat ∧
    q.vTok.toNat = vTok.toNat + c.toNat ∧
    vTok.toNat + c.toNat ≤ Rules.SUPPLY + gap.toNat ∧
    q.out.toNat = Rules.net x ∧
    q.creator.toNat = Rules.creatorPart (Rules.fee x) ∧
    q.pad.toNat = Rules.padPart (Rules.fee x) := by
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
  have h100 : (g / 100).toNat = g.toNat / 100 := by rw [UInt64.toNat_div]; rfl
  have hle : g.toNat / 100 ≤ g.toNat := Nat.div_le_self ..
  have h5 : (g / 100 / 5).toNat = g.toNat / 100 / 5 := by rw [UInt64.toNat_div, h100]; rfl
  have h5le : g.toNat / 100 / 5 ≤ g.toNat / 100 := Nat.div_le_self ..
  dsimp only
  rw [← hg]
  refine ⟨?_, hsub, hv, hv ▸ hmax', ?_, ?_, h5⟩
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h100]; rfl
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h100, h5]; rfl

#print axioms quoteBuy_is_the_rule
#print axioms quoteSell_is_the_rule

end Graduate.Matches
