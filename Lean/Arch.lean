import OAI.NumberTheory.RankCircuits.Modular.Comparison
import Mathlib.Analysis.Complex.Basic

/-!
The same rational witnesses work at every archimedean embedding.
Both the high-error multiplier and the scalar numerators are ordinary
integers, so their images lie in the ring of integers of any number field.
-/

namespace Eto
open OAI.NumberTheory.RankCircuits.Modular

/-- The high-error integer is chosen before the embedding. -/
theorem arch_error {K : Type} [Field K] [CharZero K] {x : ℚ} {b : ℕ}
    (h : Error b x) :
    ∃ (z : ℤ) (l : K), (x : K) = 2^b * z + l ∧
      ∀ σ : K →+* ℂ, ‖σ l‖ ≤ ((2:ℝ)^b)⁻¹ := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z, ((x - 2^b * z : ℚ) : K), ?_, ?_⟩
  · push_cast
    exact (add_sub_cancel ..).symm
  · intro σ
    rw [map_ratCast, Complex.norm_ratCast, ← Rat.cast_abs]
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hz

/-- All embeddings give the same bound on the dyadic scalar. -/
theorem arch_dyadic {K : Type} [Field K] {k : ℤ} {H : ℕ} (d : ℕ)
    (hk : |k| ≤ (2:ℤ)^H) (σ : K →+* ℂ) :
    ‖σ ((k:K)/2^d)‖ ≤ (2:ℝ)^H := by
  rw [map_div₀, map_intCast, map_pow, map_ofNat, norm_div,
    Complex.norm_intCast, norm_pow]
  have h : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)).trans (by exact_mod_cast hk)

end Eto
