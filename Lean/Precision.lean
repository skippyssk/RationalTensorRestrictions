import Arithmetic
import GlobalTest

/-!
# Precision under projection

Increasing the test precision from c to c + a covers a loss of 2^a.
The extra congruence precision becomes an integer factor.
-/

namespace Eto.Field

open OAI.NumberTheory.RankCircuits

theorem projected_error {K : Type} [Field K] [NumberField K] (π : K →ₗ[ℚ] ℚ)
    (hπ : ∀ x : K, IsIntegral ℤ x → ∃ z : ℤ, π x = z) {C : ℝ}
    (hc : ∀ x : K, ∀ M : ℝ, 0 ≤ M → (∀ σ : K →+* ℂ, ‖σ x‖ ≤ M) → |(π x : ℝ)| ≤ C*M)
    {a c n : ℕ} (ha : C ≤ (2:ℝ)^a) (hn : 1 ≤ n) {z l : K} (hz : IsIntegral ℤ z)
    (hl : ∀ σ : K →+* ℂ, ‖σ l‖ ≤ ((2:ℝ)^((c+a)*n))⁻¹) :
    Modular.Error (c*n) (π (2^((c+a)*n)*z + l)) := by
  have hb : |(π l : ℝ)| ≤ ((2:ℝ)^(c*n))⁻¹ := by
    apply (hc l _ (by positivity) hl).trans
    rw [add_mul, pow_add, mul_inv, mul_left_comm]
    have h : C ≤ (2:ℝ)^(a*n) :=
      ha.trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ hn))
    apply mul_le_of_le_one_right (by positivity)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact h
  obtain ⟨k,hk⟩ := hπ z hz
  have hs : π (2^((c+a)*n)*z) = 2^((c+a)*n) * π z := by
    simpa [Algebra.smul_def] using π.map_smul ((2:ℚ)^((c+a)*n)) z
  refine ⟨2^(a*n)*k, ?_⟩
  rw [map_add, hs, hk, add_mul, pow_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, mul_assoc, add_sub_cancel_left]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hb

theorem coord_small {C : ℝ} {a h : ℕ} (ha : C ≤ (2:ℝ)^a) {x : ℚ}
    (hx : ∃ z : ℤ, x = z) (hb : |(x : ℝ)| ≤ C * (2:ℝ)^h) :
    Modular.Small (a+h) x := by
  apply Modular.Whole.small hx
  have h' : |(x : ℝ)| ≤ (2:ℝ)^(a+h) := by
    rw [pow_add]
    exact hb.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  exact_mod_cast h'

end Eto.Field
