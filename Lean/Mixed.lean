import Separated
import Route

/-!
# From a lower bound for mixed ranks to a single entropy law

The analytic lower bound remains an explicit premise. The comparison is
the native dyadic one and the supply expansion is any sum of complex arrays.
No simultaneous row-space decomposition of the supply is assumed.
-/
namespace Eto.Angle
open scoped Classical
open Eto.Support Eto.Gibbs Filter
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    {T W C : Type} [Fintype T] [Fintype W] [Fintype C] [DecidableEq C] {n : ℕ}

/-- At least one nonzero summand has the indicated rank cost, no matter
how the approximant is split over cuts. There is only a denominator
bound on the total approximant. The summands can be arbitrary complex arrays. -/
def Robust (t : (∀ p,I p) → ℤ) (c : ℕ) (S : C → Finset P) (R : C → ℝ) : Prop :=
  ∀ H : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ (Z : Grid I n → ℚ), Near t c H n Z →
    ∀ (F : C → Grid I n → ℂ) (r : C → ℕ),
      (∀ x, (Z x : ℂ) = ∑ k, F k x) → (∀ k, RectN (S k) (F k) (r k)) →
      ∃ k, Real.exp ((n:ℝ) * (R k - η)) ≤ r k

variable [∀ p,Fintype (J p)]

def selected (N : W → SiteMatrices I J n) (α : ℚ) (Y : T → (∀ p,J p) → ℂ)
    (f : (Fin n → T) → C) (k : C) (x : Grid I n) : ℂ :=
  ∑ w with f w = k, ∑ j, transform (N j) α (word Y w) x

omit [Fintype C] in
theorem selected_rect (N : W → SiteMatrices I J n) (α : ℚ) (Y : T → (∀ p,J p) → ℂ)
    (f : (Fin n → T) → C) (k : C) (S : Finset P)
    (r : T → ℕ) (hr : ∀ t, Rect S (Y t) (r t)) :
    RectN S (selected N α Y f k)
      (∑ w with f w = k, ∑ _ : W, ∏ i, r (w i)) := by
  let L := Finset.univ.filter (fun w => f w = k)
  let F (w : L) (x) := ∑ j, transform (N j) α (word Y w.val) x
  have ok (w : L) : RectN S (F w) (∑ _ : W, ∏ i, r (w.val i)) :=
    rect_sum S (fun j => transform (N j) α (word Y w.val)) _
      (fun j => (word_rect S Y r hr w.val).image (N j) α)
  have result := rect_sum S F _ ok
  have ev : selected N α Y f k = fun x => ∑ w : L, F w x := by
    funext x
    exact (Finset.sum_coe_sort L (fun w => ∑ j, transform (N j) α (word Y w) x)).symm
  rw [ev,← Finset.sum_coe_sort L (fun w => ∑ _ : W, ∏ i, r (w i))]
  exact result

omit [Fintype C] in
theorem selected_cost (f : (Fin n → T) → C) (k : C) (r : T → ℕ)
    (B : T → ℝ) (hb : ∀ i, (r i : ℝ) ≤ Real.exp (B i))
    {η : ℝ} (count : (Fintype.card W : ℝ) ≤ Real.exp (η*n)) :
    ((∑ w with f w = k, ∑ _ : W, ∏ i, r (w i) : ℕ) : ℝ) ≤
      Real.exp (η*n) * ∑ w with f w = k, Real.exp (∑ i, B (w i)) := by
  simp only [Nat.cast_sum,Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [Nat.cast_mul, Nat.cast_prod,Nat.cast_id, Real.exp_sum]
  exact mul_le_mul count (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => hb _))
    (by positivity) (by positivity)

set_option maxHeartbeats 1400000 in
theorem entropy_of_robust {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (c : ℕ) (hc : 0 < c) (S : C → Finset P) (R : C → ℝ)
    (low : Robust t c S R)
    (Y : T → (∀ p,J p) → ℂ) (hu : ∀ y, (u y : ℂ) = ∑ i, Y i y)
    (r : C → T → ℕ) (sep : ∀ k i, Rect (S k) (Y i) (r k i))
    (B : C → T → ℝ) (hb : ∀ k i, (r k i : ℝ) ≤ Real.exp (B k i)) :
    ∃ p : T → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ k, R k ≤ entropy p + ∑ i, p i * B k i := by
  apply law B R
  intro ε he
  obtain ⟨H,ev⟩ := near_images h c hc (ε/2) (half_pos he)
  filter_upwards [ev,low H (ε/2) (half_pos he)] with n hn l
  obtain ⟨W,fin,α,N,count,near⟩ := hn
  apply route_of_dec
  intro f
  have rep (x) : (approximate u (fun _ => α) N x : ℂ) =
      ∑ k, selected N α Y f k x := by
    rw [transformed_sum u Y hu]
    exact (Finset.sum_fiberwise Finset.univ f _).symm
  obtain ⟨k,hk⟩ := l _ near (selected N α Y f) _ rep
    (fun k => selected_rect N α Y f k (S k) (r k) (sep k))
  refine ⟨k,?_⟩
  apply le_of_mul_le_mul_left _ (Real.exp_pos (ε/2*n))
  rw [← Real.exp_add,show ε/2*n + n*(R k-ε) = (n:ℝ)*(R k-ε/2) by ring]
  exact hk.trans (selected_cost f k (r k) (B k) (hb k) count)

end
end Eto.Angle
