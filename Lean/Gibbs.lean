import GlobalTest

/-!
# Finite entropy bounds

The comparison weights need only sum to at most one. They must be
positive on the support of the corresponding marginal. All logarithms
are natural.
-/

namespace Eto.Gibbs

open scoped Classical
noncomputable section
variable {X D P : Type} [Fintype X] [Fintype D] [Fintype P]

/-- Push forward a mass function along a map of finite sets. -/
def marg (h : X → ℝ) (f : X → D) (d : D) : ℝ := ∑ x with f x = d, h x

/-- Shannon entropy, with 0 log 0 = 0. -/
def entropy (m : D → ℝ) : ℝ := ∑ d, -(m d) * Real.log (m d)

theorem marg_sum (h : X → ℝ) (f : X → D) (g : D → ℝ) :
    ∑ d, marg h f d * g d = ∑ x, h x * g (f x) := by
  simp only [marg, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private theorem single {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (pos : p ≠ 0 → 0 < q) :
    -p * Real.log p ≤ p * (-Real.log q) + (q - p) := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa using hq
  have g := pos h.ne'
  have e := Real.log_le_sub_one_of_pos (div_pos g h)
  rw [Real.log_div g.ne' h.ne'] at e
  have aux := mul_le_mul_of_nonneg_right e h.le
  rw [sub_mul (q/p), div_mul_cancel₀ _ h.ne'] at aux
  linarith only [aux]

/-- A probability distribution has marginal entropy bounded by the
expected negative log of any dominating code on the marginal alphabet. -/
theorem marginal (q : D → ℝ) (f : X → D) (h : X → ℝ)
    (hq : ∀ d, 0 ≤ q d) (sq : ∑ d, q d ≤ 1)
    (hh : ∀ x, 0 ≤ h x) (sh : ∑ x, h x = 1)
    (pos : ∀ x, h x ≠ 0 → 0 < q (f x)) :
    entropy (marg h f) ≤ ∑ x, h x * (-Real.log (q (f x))) := by
  have sm : ∑ d, marg h f d = 1 := by
    simpa only [mul_one,sh] using marg_sum h f (fun _ => 1)
  have hp (d : D) (hd : marg h f d ≠ 0) : 0 < q d := by
    by_contra hq'
    apply hd
    apply Finset.sum_eq_zero
    intro x hx
    have e := (Finset.mem_filter.mp hx).2
    by_contra hne
    exact hq' (e ▸ pos x hne)
  calc
    _ ≤ ∑ d, (marg h f d * (-Real.log (q d)) + (q d - marg h f d)) :=
      Finset.sum_le_sum fun d _ => single
        (Finset.sum_nonneg fun x _ => hh x) (hq d) (hp d)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        marg_sum h f (fun d => -Real.log (q d)), sm]
      exact add_le_of_nonpos_right (sub_nonpos.mpr sq)

/-- A pointwise weighted cost bound on the support of the joint distribution
controls the corresponding weighted sum of marginal entropies. -/
theorem weighted {D : P → Type} [∀ p, Fintype (D p)]
    (θ : P → ℝ) (q : ∀ p, D p → ℝ) (f : ∀ p, X → D p) (h : X → ℝ) {R : ℝ}
    (hθ : ∀ p, 0 ≤ θ p) (hq : ∀ p d, 0 ≤ q p d) (sq : ∀ p, ∑ d, q p d ≤ 1)
    (hh : ∀ x, 0 ≤ h x) (sh : ∑ x, h x = 1)
    (pos : ∀ p x, h x ≠ 0 → 0 < q p (f p x))
    (bound : ∀ x, h x ≠ 0 → ∑ p, θ p * (-Real.log (q p (f p x))) ≤ R) :
    ∑ p, θ p * entropy (marg h (f p)) ≤ R := by
  calc
    _ ≤ ∑ p, θ p * ∑ x, h x * (-Real.log (q p (f p x))) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (marginal (q p) (f p) h (hq p) (sq p) hh sh (pos p)) (hθ p)
    _ = ∑ x, h x * ∑ p, θ p * (-Real.log (q p (f p x))) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
    _ ≤ ∑ x, h x * R := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hne : h x = 0
      · simp [hne]
      · exact mul_le_mul_of_nonneg_left (bound x hne) (hh x)
    _ = R := by rw [← Finset.sum_mul, sh, one_mul]

end
end Eto.Gibbs
