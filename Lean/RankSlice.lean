import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# A signed-basis slice bound for the three-site diagonal

If three linearly independent families of sign rows pair to zero on
the diagonal in every triple, their total size is at most twice the
alphabet size. A single integral linear combination of the first
family can retain its whole support by successively doubling.
-/

namespace Eto.RankLimit
open scoped Matrix

variable {D I J K : Type} [Fintype D]

private theorem combine (A : I → D → ℤ) (ha : ∀ i x, |A i x| ≤ 1)
    (B : J → D → ℤ) (C : K → D → ℤ)
    (hz : ∀ i j k, ∑ x, A i x * B j x * C k x = 0) (S : Finset I) :
    ∃ g : D → ℤ, (∀ i ∈ S, ∀ x, g x = 0 → A i x = 0) ∧
      ∀ j k, ∑ x, g x * B j x * C k x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨g,supp,zero⟩ := ih
    refine ⟨fun x => A i x + 2 * g x, ?_, fun j k => ?_⟩
    · intro u hu x hx
      have ax := abs_le.mp (ha i x)
      change A i x + 2 * g x = 0 at hx
      have pair : A i x = 0 ∧ g x = 0 := by omega
      rcases Finset.mem_insert.mp hu with rfl|h
      · exact pair.1
      · exact supp u h x pair.2
    · simp only [add_mul, mul_assoc (2 : ℤ), Finset.sum_add_distrib, ← Finset.mul_sum,
        hz, zero, mul_zero, add_zero]

theorem slice_bound [Fintype I] [Fintype J] [Fintype K]
    (A : I → D → ℤ) (B : J → D → ℤ) (C : K → D → ℤ)
    (ha : ∀ i x, |A i x| ≤ 1)
    (liA : LinearIndependent ℚ (fun i x => (A i x : ℚ)))
    (liB : LinearIndependent ℚ (fun j x => (B j x : ℚ)))
    (liC : LinearIndependent ℚ (fun k x => (C k x : ℚ)))
    (hz : ∀ i j k, ∑ x, A i x * B j x * C k x = 0) :
    Fintype.card I + Fintype.card J + Fintype.card K ≤ 2 * Fintype.card D := by
  classical
  obtain ⟨g,supp,zero⟩ := combine A ha B C hz Finset.univ
  let U : Matrix I D ℚ := Matrix.of fun i x => (A i x : ℚ)
  let V : Matrix J D ℚ := Matrix.of fun j x => (B j x : ℚ)
  let W : Matrix K D ℚ := Matrix.of fun k x => (C k x : ℚ)
  let G := Matrix.diagonal (fun x => (g x : ℚ))
  let L := Matrix.diagonal (fun x => (g x : ℚ)⁻¹)
  have fix : U * G * L = U := by
    ext i x
    rw [Matrix.mul_diagonal,Matrix.mul_diagonal]
    by_cases h : g x = 0
    · simp [U,supp i (Finset.mem_univ i) x h]
    exact mul_inv_cancel_right₀ (by exact_mod_cast h) _
  have van : V * G * Wᵀ = 0 := by
    ext j k
    rw [Matrix.mul_apply]
    simp only [G,V,W,Matrix.mul_diagonal,Matrix.of_apply,Matrix.transpose_apply,Matrix.zero_apply]
    simp_rw [mul_comm (B j _ : ℚ) (g _ : ℚ)]
    exact_mod_cast zero j k
  have ru : U.rank = Fintype.card I := LinearIndependent.rank_matrix liA
  have rv : V.rank = Fintype.card J := LinearIndependent.rank_matrix liB
  have rw' : W.rank = Fintype.card K := LinearIndependent.rank_matrix liC
  have ge := (Matrix.rank_mul_le_left (U * G) L).trans (Matrix.rank_mul_le_right U G)
  rw [fix,ru] at ge
  have le := Matrix.rank_mul_ge V G
  have le' := Matrix.rank_mul_ge (V * G) Wᵀ
  rw [van, Matrix.rank_zero, Matrix.rank_transpose, rw'] at le'
  omega

end Eto.RankLimit

#print axioms Eto.RankLimit.slice_bound
