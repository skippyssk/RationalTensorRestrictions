import Gibbs

/-!
# Entropy of finite tuples and projections

The product of the coordinate marginals is a probability law and gives
the subadditivity bound by Gibbs' inequality. For a projection it suffices
that the finer observation determine the coarser one on the support.
-/

namespace Eto.Gibbs
open scoped Classical

variable {X D : Type} [Fintype X] [Fintype D]

private theorem mass_one (h : X → ℝ) (f : X → D) (sh : ∑ x, h x = 1) :
    ∑ d, marg h f d = 1 := by
  simpa only [mul_one,sh] using marg_sum h f (fun _ => 1)

omit [Fintype D] in
private theorem mass_pos (h : X → ℝ) (f : X → D)
    (hh : ∀ x, 0 ≤ h x) (x : X) (hx : h x ≠ 0) : 0 < marg h f (f x) := by
  apply (lt_of_le_of_ne (hh x) (Ne.symm hx)).trans_le
  exact Finset.single_le_sum (f := h) (fun y _ => hh y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x,rfl⟩)

private theorem mean_log (h : X → ℝ) (f : X → D) :
    entropy (marg h f) = ∑ x, h x * (-Real.log (marg h f (f x))) := by
  simpa only [entropy,neg_mul,mul_neg] using
    marg_sum h f (fun d => -Real.log (marg h f d))

/-- The entropy of a finite tuple is bounded by the sum of the
entropies of its coordinates. -/
theorem entropy_tuple_dec {P : Type} [Fintype P] [DecidableEq P] {D : P → Type} [∀ p, Fintype (D p)]
    (h : X → ℝ) (f : ∀ p, X → D p) (hh : ∀ x, 0 ≤ h x) (sh : ∑ x, h x = 1) :
    entropy (marg h (fun x p => f p x)) ≤ ∑ p, entropy (marg h (f p)) := by
  let q (d : ∀ p,D p) := ∏ p, marg h (f p) (d p)
  have nn (d) : 0 ≤ q d := Finset.prod_nonneg fun _ _ =>
    Finset.sum_nonneg fun x _ => hh x
  have mass : ∑ d, q d ≤ 1 := by
    unfold q
    rw [← Fintype.prod_sum (fun p => marg h (f p))]
    simp only [mass_one h _ sh,Finset.prod_const_one,le_refl]
  have pos (x) (hx : h x ≠ 0) : 0 < q (fun p => f p x) :=
    Finset.prod_pos fun p _ => mass_pos h (f p) hh x hx
  apply (marginal q (fun x p => f p x) h nn mass hh sh pos).trans
  simp only [mean_log]
  rw [Finset.sum_comm (s := (Finset.univ : Finset P))]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : h x = 0
  · simp [hx]
  · unfold q
    rw [Real.log_prod (fun p _ => (mass_pos h (f p) hh x hx).ne'),
      ← Finset.sum_neg_distrib, Finset.mul_sum]

/-- Classical version when no decision procedure on sites was chosen. -/
theorem entropy_tuple {P : Type} [Fintype P] {D : P → Type} [∀ p, Fintype (D p)]
    (h : X → ℝ) (f : ∀ p, X → D p) (hh : ∀ x, 0 ≤ h x) (sh : ∑ x, h x = 1) :
    entropy (marg h (fun x p => f p x)) ≤ ∑ p, entropy (marg h (f p)) := by
  exact entropy_tuple_dec h f hh sh

/-- A function of the observation on the support cannot have more
entropy than the observation itself. -/
theorem entropy_proj {U : Type} [Fintype U] (h : X → ℝ) (f : X → D) (g : X → U)
    (hh : ∀ x, 0 ≤ h x) (sh : ∑ x, h x = 1)
    (proj : ∀ x y, h x ≠ 0 → h y ≠ 0 → g x = g y → f x = f y) :
    entropy (marg h f) ≤ entropy (marg h g) := by
  apply (marginal (marg h f) f h (fun _ => Finset.sum_nonneg fun x _ => hh x)
    (mass_one h f sh).le hh sh (mass_pos h f hh)).trans
  rw [mean_log]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : h x = 0
  · simp [hx]
  refine mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (mass_pos h g hh x hx) ?_)) (hh x)
  simp only [marg,Finset.sum_filter]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : h y = 0
  · simp [hy]
  by_cases hxy : g y = g x
  · simp [hxy,proj y x hy hx hxy]
  · rw [ite_eq_right hxy]
    exact ite_nonneg (hh y) le_rfl

end Eto.Gibbs

#print axioms Eto.Gibbs.entropy_tuple_dec
#print axioms Eto.Gibbs.entropy_tuple
#print axioms Eto.Gibbs.entropy_proj
