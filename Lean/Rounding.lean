import SupportPower

/-!
# Rounding lengths on a common mesh

Round every letter length upward. This can only decrease its exponential
weight. Normalization of the site weights bounds the increase in weighted
length by one mesh interval per copy.
-/

namespace Eto.Support

/-- A single choice of integer lengths works at every power. -/
theorem rounding {V : Type} [Fintype V] {A : V → Type} [∀ p,Fintype (A p)]
    (θ : V → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    (Y : (∀ p,A p) → ℂ) (L : ∀ p,A p → ℝ) (hL : ∀ p a, 0 ≤ L p a)
    (hk : ∀ p, (∑ a, Real.exp (-L p a)) ≤ 1)
    {R : ℝ} (hR : ∀ a, Y a ≠ 0 → ∑ p, θ p * L p (a p) ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ∀ p,A p → ℕ, (∀ p, (∑ a, Real.exp (-(δ * r p a))) ≤ 1) ∧
      ∀ (n : ℕ) (w : Grid A n), amplitude Y w ≠ 0 →
        ∑ p, θ p * (δ * cost (r p) (w p)) ≤ n*(R+δ) := by
  let r (p : V) (a : A p) := ⌈L p a / δ⌉₊
  have lower (p : V) (a : A p) : L p a ≤ δ * r p a := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have upper (p : V) (a : A p) : δ * r p a ≤ L p a + δ := by
    have h := Nat.ceil_lt_add_one (div_nonneg (hL p a) hδ.le)
    apply (mul_le_mul_of_nonneg_left h.le hδ.le).trans
    rw [mul_add,mul_one,mul_div_cancel₀ _ hδ.ne']
  have single (a : ∀ p,A p) (ha : Y a ≠ 0) :
      ∑ p, θ p * (δ * r p (a p)) ≤ R + δ := by
    calc
      _ ≤ ∑ p, θ p * (L p (a p) + δ) := Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (upper p (a p)) (hθ p)
      _ ≤ R + δ := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
        exact add_le_add_left (hR a ha) _
  refine ⟨r,fun p => (Finset.sum_le_sum fun a _ =>
    Real.exp_le_exp.mpr (neg_le_neg (lower p a))).trans (hk p),?_⟩
  intro n w hw
  simp only [cost,Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  have support (i : Fin n) : Y (fun p => w p i) ≠ 0 :=
    fun h => hw (Finset.prod_eq_zero (Finset.mem_univ i) h)
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ (R+δ) (fun i _ => single _ (support i))

end Eto.Support

#print axioms Eto.Support.rounding
