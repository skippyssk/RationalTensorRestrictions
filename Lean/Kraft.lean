import GlobalTest

/-!
# Counts and exponential weights

Partial counts dominate sums of nonnegative decreasing weights. The
exponential bound for letters then tensorizes exactly over words.
-/

namespace Eto.Kraft

noncomputable section

variable {D A : Type} [Fintype D] [Fintype A]

private def gap (l : D → ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i, if l i < t then f (l i) - f t else 0

private theorem step (l : D → ℕ) (f : ℕ → ℝ) (t : ℕ) :
    gap l f (t+1) = gap l f t +
      (Fintype.card {i // l i < t+1} : ℝ) * (f t - f (t+1)) := by
  unfold gap
  rw [Fintype.card_subtype, ← Finset.sum_boole, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (l i) t with h | h | h
  · simp [h,show l i < t+1 by omega]
  · simp [h]
  · simp [show ¬ l i < t+1 by omega,show ¬ l i < t by omega]

private theorem restore (l : D → ℕ) (f : ℕ → ℝ) (t : ℕ) :
    (∑ i, if l i < t then f (l i) else 0) =
      gap l f t + (Fintype.card {i // l i < t} : ℝ) * f t := by
  unfold gap
  rw [Fintype.card_subtype, ← Finset.sum_boole, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : l i < t <;> simp [h]

/-- Telescoping against the cumulative counts up to the cutoff T. -/
theorem cumulative (l : D → ℕ) (r : A → ℕ) (C T : ℕ)
    (h : ∀ t ≤ T, Fintype.card {i // l i < t} ≤ C * Fintype.card {a // r a < t})
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ i : D, if l i < T then Real.exp (-(δ * l i)) else 0) ≤
      (C : ℝ) * ∑ a, Real.exp (-(δ * r a)) := by
  let f (t : ℕ) := Real.exp (-(δ * t))
  have scale (t : ℕ) (ht : t ≤ T) (x : ℝ) (hx : 0 ≤ x) :
      (Fintype.card {i // l i < t} : ℝ) * x ≤
        (C : ℝ) * ((Fintype.card {a // r a < t} : ℝ) * x) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h t ht) hx
  have partial_bound (t : ℕ) (ht : t ≤ T) : gap l f t ≤ (C : ℝ) * gap r f t := by
    induction t with
    | zero => simp [gap]
    | succ t ih =>
      rw [step, step, mul_add]
      refine add_le_add (ih (by omega)) (scale _ ht _ (sub_nonneg.mpr ?_))
      exact Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ t) hδ))
  change (∑ i, if l i < T then f (l i) else 0) ≤ (C:ℝ) * ∑ a, f (r a)
  calc
    _ ≤ (C:ℝ) * ∑ a, (if r a < T then f (r a) else 0) := by
      rw [restore, restore, mul_add]
      exact add_le_add (partial_bound T le_rfl) (scale _ le_rfl _ (Real.exp_pos _).le)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
      split
      · exact le_rfl
      · exact (Real.exp_pos _).le

/-- The weighted sum factors as the n-th power of the single-letter sum. -/
theorem words (r : A → ℕ) (δ : ℝ) (h : (∑ a, Real.exp (-(δ * r a))) ≤ 1)
    (n : ℕ) :
    (∑ w : Fin n → A, Real.exp (-(δ * (∑ i, r (w i) : ℕ)))) ≤ 1 := by
  simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => Real.exp (-(δ * r a))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h

end
end Eto.Kraft
