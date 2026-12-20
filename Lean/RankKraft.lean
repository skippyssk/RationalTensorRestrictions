import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the low-cost rows of a signed output basis

At mesh log(13/8), lengths 1 and 2 satisfy Kraft's inequality.
For a weight-one input its three costs sum to four, and 4/3 times
the mesh is strictly below log 2.
-/
noncomputable section
namespace Eto.RankLimit
open Filter

def mesh := Real.log (13/8)

theorem mesh_pos : 0 < mesh := Real.log_pos (by norm_num)

theorem mesh_code : Real.exp (-mesh) + Real.exp (-(mesh * 2)) ≤ 1 := by
  rw [Real.exp_neg, Real.exp_neg, mul_two, Real.exp_add, mesh, Real.exp_log (by norm_num)]
  norm_num

theorem gap : 4 * mesh < 3 * Real.log 2 := by
  have h := Real.log_lt_log (show 0 < (13/8:ℝ)^4 by norm_num)
    (show (13/8:ℝ)^4 < 2^3 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num [mesh] at *
  exact h

def rate := (Real.log 2 - 4 * mesh / 3)/2

theorem rate_pos : 0 < rate := by
  unfold rate
  linarith [gap]

theorem budget : ∀ᶠ n : ℕ in atTop, ∀ (D : Type) [Fintype D] (l : D → ℕ),
    (∑ i, if l i < 2*n+1 then Real.exp (-(mesh * l i)) else 0) ≤ Real.exp (rate*n) →
      3 * (Finset.univ.filter (fun i => 3*l i ≤ 4*n)).card < 2^n := by
  have large : ∀ᶠ n : ℕ in atTop, Real.log 3 / rate < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [large] with n hn D fin l h
  let s := Finset.univ.filter (fun i => 3*l i ≤ 4*n)
  let b := (4 * mesh / 3) * n
  have sm : (s.card : ℝ) * Real.exp (-b) ≤ Real.exp (rate*n) := by
    apply le_trans _ h
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) ?_)
    · intro i hi
      have lo := (Finset.mem_filter.mp hi).2
      rw [ite_eq_left (by omega)]
      apply Real.exp_le_exp.mpr
      have lr : 3 * (l i : ℝ) ≤ 4 * n := by exact_mod_cast lo
      unfold b
      nlinarith [mul_le_mul_of_nonneg_left lr mesh_pos.le]
    · intros
      split <;> positivity
  have strict : Real.log 3 < rate * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ rate_pos).mp hn
  have step : (3:ℝ) * s.card < 2^n := by
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos (-b)).le
    rw [mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left sm (show (0:ℝ) ≤ 3 by norm_num))
    calc
      _ = Real.exp (Real.log 3 + rate*n) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ < Real.exp (n*Real.log 2 + -b) := by
        apply Real.exp_lt_exp.mpr
        unfold rate b at *
        linarith
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast step

end Eto.RankLimit

#print axioms Eto.RankLimit.budget
