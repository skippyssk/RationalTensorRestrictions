import PowerBudget

/-!
# Integer lengths from a polynomial bound on the sum of weights

Adding the logarithm of the bound normalizes the weights. Rounding up
adds at most one more unit, so the total cost increase per letter tends
to zero as the word length grows.
-/

open Filter
namespace Eto.Support

/-- The logarithmic normalization and rounding costs are sublinear. -/
theorem type_budget (A : Type) [Fintype A] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      1 + Real.log (((n+1)^Fintype.card A : ℕ) : ℝ) ≤ η*n := by
  have hp := half_pos hη
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(η/2))
  filter_upwards [power_budget hp 0 0 0 (Fintype.card A),
    eventually_ge_atTop N] with n h hn
  have unit : (1:ℝ) ≤ η/2 * n := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (hN.le.trans (by exact_mod_cast hn))
  have small : ((n+1)^Fintype.card A : ℕ) ≤ Real.exp (η/2*n) := by
    have e := h 1 (by simpa using Real.one_le_exp (by positivity : 0 ≤ η/2/2*n))
    apply le_trans _ e
    exact_mod_cast (show (n+1)^Fintype.card A ≤
      1 * (n+1)^Fintype.card A * ((0+0+0)*n + 2) by simp)
  have logle := (Real.log_le_iff_le_exp (by positivity)).mpr small
  apply (add_le_add unit logle).trans
  rw [← add_mul,add_halves]

/-- Normalize and round all the lengths of words at a fixed power. -/
theorem type_ceiling {A : Type} [Fintype A] {n : ℕ}
    (h : (Fin n → A) → ℝ) (hn : ∀ w, 0 ≤ h w)
    (hs : (∑ w, Real.exp (-h w)) ≤ (((n+1)^Fintype.card A : ℕ) : ℝ)) :
    ∃ r : (Fin n → A) → ℕ, (∑ w, Real.exp (-(r w : ℝ))) ≤ 1 ∧
      ∀ w, (r w : ℝ) ≤ h w + Real.log (((n+1)^Fintype.card A : ℕ) : ℝ) + 1 := by
  let B : ℝ := ((n+1)^Fintype.card A : ℕ)
  have one : 1 ≤ B := by
    unfold B
    exact_mod_cast (show 1 ≤ (n+1)^Fintype.card A from one_le_pow₀ (by omega))
  have pos : 0 < B := zero_lt_one.trans_le one
  refine ⟨fun w => ⌈h w + Real.log B⌉₊,?_,fun w =>
    (Nat.ceil_lt_add_one (add_nonneg (hn w) (Real.log_nonneg one))).le⟩
  calc
    _ ≤ ∑ w, Real.exp (-(h w + Real.log B)) :=
      Finset.sum_le_sum fun w _ => Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))
    _ = (∑ w, Real.exp (-h w)) / B := by
      simp only [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log pos,
        div_eq_mul_inv,Finset.sum_mul]
    _ ≤ 1 := (div_le_one pos).mpr hs

end Eto.Support

#print axioms Eto.Support.type_budget
#print axioms Eto.Support.type_ceiling
