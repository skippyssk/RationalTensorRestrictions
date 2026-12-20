import EtoStatement

namespace Eto

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.EllipticRank.Star.Pump

/-- Apply the same split to every kept message, tensored with the exact
residual block. Collect all rational coefficients into one per term. -/
theorem expansion {I X : Type} [Fintype X] {n N q r : ℕ}
    (e : Split n N q r) (x : Fin n → X) (U : Finset (Fin N → I))
    (w : I → (Fin q → X) → ℚ) (d : I → ℚ) (z : I → (Fin q → X) → ℤ)
    (f : (Fin r → X) → ℚ) (g : (Fin r → X) → (Fin r → X) → ℤ) (t : X → ℤ)
    (hw : ∀ i a, w i a = d i * (z i a : ℚ))
    (ht : ∀ a, (↑(tpow t r a) : ℚ) = ∑ j, f j * g j a) :
    (↑(tpow t r (back e x)) : ℚ) * (∑ i ∈ U, message w i (front e x)) =
      ∑ p : (↥U × (Fin r → X)), ((∏ k, d (p.1.val k)) * f p.2) *
        (↑((∏ k, z (p.1.val k) (front e x k)) * g p.2 (back e x)) : ℚ) := by
  rw [mul_comm, ← Finset.sum_coe_sort U, ht, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [message, hw, Finset.prod_mul_distrib, Int.cast_mul, Int.cast_prod]
  ring

end Eto
