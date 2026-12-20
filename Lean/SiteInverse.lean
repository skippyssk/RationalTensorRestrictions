import ExactOne

/-! # Composition and left inverses of sitewise rational maps -/
namespace Eto.OneStep
open scoped Classical
variable {P : Type} [Fintype P] [DecidableEq P] {I J L : P → Type}
    [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] [∀ p,Fintype (L p)]

omit [∀ p,Fintype (L p)] in
private theorem compose (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ)
    (M : ∀ p,I p → J p → ℚ)
    (h : ∀ a, x a = ∑ b, y b * ∏ p, M p (a p) (b p))
    (N : ∀ p,L p → I p → ℚ) (a : ∀ p,L p) :
    (∑ b, x b * ∏ p, N p (a p) (b p)) =
      ∑ c, y c * ∏ p, (Matrix.of (N p) * Matrix.of (M p)) (a p) (c p) := by
  simp only [h,Finset.sum_mul,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,
    Finset.mul_sum,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc,mul_comm (∏ p, M p (b p) (c p))]

theorem reverse_maps (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ)
    (M : ∀ p,I p → J p → ℚ)
    (h : ∀ a, x a = ∑ b, y b * ∏ p, M p (a p) (b p))
    (N : ∀ p,J p → I p → ℚ)
    (inv : ∀ p, Matrix.of (N p) * Matrix.of (M p) = 1) : OneStep y x := by
  refine ⟨N,fun a => ?_⟩
  rw [compose x y M h N a]
  simp [inv,Matrix.one_apply,Fintype.prod_ite_zero,← funext_iff]

omit [∀ p,Fintype (I p)] in
theorem trans {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ} {z : (∀ p,L p) → ℚ}
    (h : OneStep x y) (g : OneStep y z) : OneStep x z := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := g
  exact ⟨fun p => Matrix.of (N p) * Matrix.of (M p),
    fun a => (hN a).trans (compose y z M hM N a)⟩

end Eto.OneStep
