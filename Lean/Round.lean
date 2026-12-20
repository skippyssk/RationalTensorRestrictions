import OAI.NumberTheory.EllipticRank.Star.Power.Punch

/-!
Rounding the coefficients after forming complete words of integral block
maps. The new error can be paid entirely from the low error budget.
-/

namespace Eto
open OAI.NumberTheory.RankCircuits.Modular

private theorem round_one (a b : ℕ) (x : ℚ) (hx : |x| ≤ 2^a) :
    ∃ k : ℤ, |k| ≤ (2:ℤ)^(a+b+1) ∧ |x - (k:ℚ)/2^b| ≤ (2^b)⁻¹ := by
  have p : 0 < (2:ℚ)^b := by positivity
  let k := ⌊x * 2^b⌋
  have h₁ : (k:ℚ) ≤ x * 2^b := Int.floor_le _
  have h₂ : x * 2^b < (k:ℚ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, ?_, ?_⟩
  · have h : |x * 2^b| ≤ (2:ℚ)^(a+b) := by
      rw [abs_mul, abs_of_pos p, pow_add]
      exact mul_le_mul_of_nonneg_right hx p.le
    obtain ⟨lo,hi⟩ := abs_le.mp h
    have one : 1 ≤ (2:ℚ)^(a+b) := one_le_pow₀ one_le_two
    have bd : |(k:ℚ)| ≤ (2:ℚ)^(a+b+1) := by
      rw [pow_succ, abs_le]
      constructor <;> linarith
    exact_mod_cast bd
  · rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ p).mpr h₁)), ← one_div,
      le_div_iff₀ p, sub_mul, div_mul_cancel₀ _ p.ne']
    linarith

/-- Round an entire list with one common dyadic denominator. The output
integer arrays stay unchanged, even when the coefficients had odd denominators. -/
theorem round_sum {A W : Type} [Fintype W] (n c h : ℕ) (hn : 0 < n)
    (z : W → A → ℤ) (d : W → ℚ) (t : A → ℚ)
    (hw : Fintype.card W ≤ 2^(h*n))
    (hz : ∀ w a, |z w a| ≤ (2:ℤ)^(h*n))
    (hd : ∀ w, |d w| ≤ (2:ℚ)^(h*n))
    (ht : ∀ a, Error (c*n+1) (t a - ∑ w, d w * z w a)) :
    ∃ k : W → ℤ, (∀ w, |k w| ≤ (2:ℤ)^((c+3*h+4)*n)) ∧
      ∀ a, Error (c*n) (t a - ∑ w, ((k w:ℚ)/2^((c+2*h+2)*n)) * z w a) := by
  let b := (c+2*h+2)*n
  choose k bound err using fun w => round_one (h*n) b (d w) (hd w)
  refine ⟨k, fun w => (bound w).trans (pow_le_pow_right₀ one_le_two ?_), ?_⟩
  · unfold b
    simp only [add_mul, mul_assoc]
    omega
  intro a
  let f (w : W) := (z w a : ℚ) * (d w - (k w : ℚ) / 2^b)
  have ef (w : W) : Error (c*n+1+h*n) (f w) := by
    apply Error.of_abs
    apply abs_mul_tiny (k := h*n)
    · exact_mod_cast hz w a
    apply (err w).trans
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_right₀ one_le_two
    unfold b
    simp only [add_mul, mul_assoc]
    omega
  have es := Error.add (ht a) (Error.sum ef hw)
  convert es using 1
  have e : ∑ w, f w = (∑ w, d w * z w a) -
      ∑ w, ((k w:ℚ)/2^b) * z w a := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by unfold f; ring
  rw [e]
  unfold b
  ring

end Eto
