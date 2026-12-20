import ChainPower
import Threshold
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Matching dependence on the list length for a fixed family

The tensors below are identical. Even on this pair a preassigned family
of K masks may need nearly n*K bits per entry to detect its failure.
Changing the family to a single identity immediately works.
-/
namespace Eto.Chain
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

def Miss (n k l : ℕ) : Prop :=
  ∃ M : Fin k → SiteMatrices Bits Bits n,
    (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
    Pivot.Short (fun w => contract ones (M w)) (tpow ones n) l ∧
    ∃ e : Words Bits n → ℤ, (∀ w, ∑ a, e a * contract ones (M w) a = 0) ∧
      ∑ a, e a * tpow ones n a ≠ 0

theorem miss {n k l : ℕ} (hn : 0 < n) (cap : k+1 ≤ 2^n) (h : 3*n+l < n*k) :
    Miss n k l := by
  apply power hn cap
  rw [← pow_add]
  exact pow_lt_pow_right₀ one_lt_two h

theorem linear_failure (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, Miss n (L+4) (L*n) := by
  filter_upwards [eventually_ge_atTop (L+5)] with n hn
  apply miss (by omega) (hn.trans Nat.lt_two_pow_self.le)
  rw [mul_add, mul_comm n L]
  omega

theorem near_quadratic (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ) ≤ Real.exp (ε*n) ∧ Miss n n (n*n-3*n-1) := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_exp_iff.mpr he)
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 4] with n hn hn4
  change (n:ℝ)^1 / Real.exp ε ^ n < 1 at hn
  rw [pow_one, div_lt_iff₀ (by positivity), one_mul, ← Real.exp_nat_mul, mul_comm] at hn
  refine ⟨hn.le,miss (by omega) Nat.lt_two_pow_self ?_⟩
  have q : 4*n ≤ n*n := Nat.mul_le_mul_right n hn4
  omega

theorem replace : FullMasks ones ones := by
  apply fullMasks_of_exact
  suffices OneStep (fun i => (ones i : ℚ)) (fun i => (ones i : ℚ)) from this.exact_restriction
  refine ⟨fun _ _ j => if j = 0 then 1 else 0,fun _ => ?_⟩
  simp only [ones,Int.cast_one,one_mul,Fintype.prod_ite_zero,Finset.prod_const_one,
    ← funext_iff]
  simp

end Eto.Chain
