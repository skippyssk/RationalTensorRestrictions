import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.Rat

/-! Strassen's seven products in trace form, tensorized over binary words. -/
namespace Eto.Triangle

/- Rows are ordered 00, 01, 10, 11. The last table pairs an output
entry (i,k) with the entry (k,i) in the third matrix. -/
private def left : Fin 2 → Fin 2 → Fin 7 → ℚ :=
  ![![![1,0,1,0,1,-1,0], ![0,0,0,0,1,0,1]],
    ![![0,1,0,0,0,1,0], ![1,1,0,1,0,0,-1]]]

private def right : Fin 2 → Fin 2 → Fin 7 → ℚ :=
  ![![![1,1,0,-1,0,1,0], ![0,0,1,0,0,1,0]],
    ![![0,0,0,1,0,0,1], ![1,0,-1,0,1,0,1]]]

private def traceRow : Fin 2 → Fin 2 → Fin 7 → ℚ :=
  ![![![1,0,0,1,-1,0,1], ![0,1,0,1,0,0,0]],
    ![![0,0,1,0,1,0,0], ![1,-1,1,0,0,1,0]]]

private theorem bit (a b c d e f : Fin 2) :
    (if b = c ∧ d = e ∧ f = a then (1:ℚ) else 0) =
      ∑ i, left a b i * right c d i * traceRow e f i := by
  revert a b c d e f
  decide +kernel

theorem seven (n : ℕ) :
    ∃ A B C : ((Fin n → Fin 2) × (Fin n → Fin 2)) → (Fin n → Fin 7) → ℚ,
      ∀ a b c : (Fin n → Fin 2) × (Fin n → Fin 2),
        (if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then (1:ℚ) else 0) =
          ∑ i, A a i * B b i * C c i := by
  refine ⟨(fun a i => ∏ t, left (a.1 t) (a.2 t) (i t)),
    (fun b i => ∏ t, right (b.1 t) (b.2 t) (i t)),
    (fun c i => ∏ t, traceRow (c.1 t) (c.2 t) (i t)), ?_⟩
  intro a b c
  have h : (if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then (1:ℚ) else 0) =
      ∏ t, (if a.2 t = b.1 t ∧ b.2 t = c.1 t ∧ c.2 t = a.1 t then (1:ℚ) else 0) := by
    simp only [Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff, forall_and]
  rw [h]
  simp only [bit, Fintype.prod_sum, Finset.prod_mul_distrib]

end Eto.Triangle

#print axioms Eto.Triangle.seven
