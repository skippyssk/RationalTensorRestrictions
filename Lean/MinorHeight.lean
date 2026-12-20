import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A uniform bound for the integers produced by clearing a square
submatrix via its adjugate. No nonsingularity assumption is needed. -/

namespace Eto

theorem minor_height {A B : Type} [Fintype B] [DecidableEq B] {d H : ℕ}
    (R : B → A → ℤ) (b : B → A) (size : Fintype.card B ≤ 2^d)
    (small : ∀ i a, |R i a| ≤ 2^H) :
    ∀ i a, |((Matrix.of (fun i j => R i (b j))).adjugate * Matrix.of R) i a| ≤
      (2:ℤ)^((d+H)*Fintype.card B) := by
  intro i a
  let M := Matrix.of (fun i j => R i (b j))
  let v := fun i => R i a
  change |M.adjugate.mulVec v i| ≤ _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  have entries (r s : B) : |(M.updateCol i v) r s| ≤ 2^H := by
    rw [Matrix.updateCol_apply]
    split
    · exact small r a
    · exact small r (b s)
  apply (Matrix.det_le (abv := AbsoluteValue.abs) (A := M.updateCol i v)
    (x := (2:ℤ)^H) entries).trans
  rw [nsmul_eq_mul, pow_mul, pow_add, mul_pow]
  have bound := (Nat.factorial_le_pow (Fintype.card B)).trans
    (Nat.pow_le_pow_left size (Fintype.card B))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end Eto

#print axioms Eto.minor_height
