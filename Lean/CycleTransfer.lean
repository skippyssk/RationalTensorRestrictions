import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Finite estimates for the cycle argument

An exponential budget at scale h ≥ 1 already bounds every participating
cost by the supply. This sign permits passing to scale one. The second
part records the rigidity of a finite average on a sphere, using only
ordered ring arithmetic so that the integer instance is exact.
-/

namespace Eto.Cycle

open Finset
variable {I E : Type} [Fintype I] [Fintype E]

/-- Remove a scale at least one while decreasing the summand costs. -/
theorem transfer (D D' : I → ℝ) (S h : ℝ) (hh : 1 ≤ h) (le : ∀ i, D i ≤ D' i)
    (budget : ∑ i, Real.exp ((D' i - S)/h) ≤ 1) :
    ∑ i, Real.exp (D i) ≤ Real.exp S := by
  have hp : 0 < h := lt_of_lt_of_le zero_lt_one hh
  rw [← div_le_one (Real.exp_pos S), div_eq_mul_inv, sum_mul]
  apply le_trans _ budget
  refine sum_le_sum fun i hi => ?_
  have one := (single_le_sum (f := fun j => Real.exp ((D' j - S)/h))
    (fun j _ => (Real.exp_pos _).le) hi).trans budget
  have neg : (D' i - S)/h ≤ 0 := Real.exp_le_one_iff.mp one
  rw [← div_eq_mul_inv,← Real.exp_sub, Real.exp_le_exp]
  have mul := mul_le_mul_of_nonpos_left hh neg
  rw [div_mul_cancel₀ _ hp.ne',mul_one] at mul
  exact (sub_le_sub (le i) le_rfl).trans mul

/-- Ordinary scores are bounded by half-perimeters on the weighted demand. -/
theorem demand_le (x d perimeter : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (le : ∀ e, d e ≤ perimeter e / 2) :
    ∑ e, x e * d e ≤ ∑ e, x e * (perimeter e / 2) :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le e) (hx e)

/-- If the supply consists of matched sides, its total score is unchanged. -/
theorem supply_eq (y d perimeter : E → ℝ)
    (matched : ∀ e, y e ≠ 0 → d e = perimeter e / 2) :
    ∑ e, y e * d e = ∑ e, y e * (perimeter e / 2) := by
  refine sum_congr rfl fun e _ => ?_
  by_cases h : y e = 0
  · simp [h]
  · rw [matched e h]

/-- Transfer the planar budget to the original nonnegative hyperedge
weights. The pointwise matching assumption concerns supply edges only. -/
theorem weighted_transfer (x : I → E → ℝ) (y d perimeter : E → ℝ)
    (h : ℝ) (hh : 1 ≤ h) (hx : ∀ i e, 0 ≤ x i e)
    (le : ∀ e, d e ≤ perimeter e / 2)
    (matched : ∀ e, y e ≠ 0 → d e = perimeter e / 2)
    (budget : ∑ i, Real.exp (((∑ e, x i e * (perimeter e / 2)) -
      ∑ e, y e * (perimeter e / 2))/h) ≤ 1) :
    ∑ i, Real.exp (∑ e, x i e * d e) ≤ Real.exp (∑ e, y e * d e) := by
  rw [supply_eq y d perimeter matched]
  exact transfer _ _ _ h hh (fun i => demand_le (x i) d perimeter (hx i) le) budget

/-- Sum-of-squares rigidity, including the case of empty index sets. -/
theorem mean_rigid_ring {J R : Type} [Fintype J]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (y : I → J → R) (z : J → R)
    (norm : ∀ i, ∑ j, (y i j)^2 = ∑ j, (z j)^2)
    (avg : ∑ i, y i = Fintype.card I • z) : ∀ i, y i = z := by
  have row (i : I) :
      ∑ j, (y i j - z j)^2 = ∑ j, (2 * z j) * (z j - y i j) := by
    calc
      _ = ((∑ j, (y i j)^2) - ∑ j, (z j)^2) +
          ∑ j, (2 * z j) * (z j - y i j) := by
        rw [← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [norm,sub_self,zero_add]
  have total : ∑ i, ∑ j, (y i j - z j)^2 = 0 := by
    simp_rw [row]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have hj : ∑ i, y i j = Fintype.card I • z j := by
      rw [← Finset.sum_apply (M := fun _ => R) j univ y,avg]
      rfl
    rw [← mul_sum,sum_sub_distrib,hj,sum_const,card_univ,sub_self,mul_zero]
  intro i
  funext j
  have h : (y i j - z j)^2 ≤ 0 := by
    rw [← total]
    exact (single_le_sum (f := fun k => (y i k - z k)^2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (single_le_sum (f := fun k => ∑ j, (y k j - z j)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mem_univ i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem mean_rigid {J : Type} [Fintype J] (y : I → J → ℤ) (z : J → ℤ)
    (norm : ∀ i, ∑ j, (y i j)^2 = ∑ j, (z j)^2)
    (avg : ∑ i, y i = Fintype.card I • z) : ∀ i, y i = z :=
  mean_rigid_ring y z norm avg

end Eto.Cycle
