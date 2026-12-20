import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a middle slice of the triangle tensor

After any three invertible rational basis changes, fixing the middle
index gives a matrix of rank at least the original edge dimension.
-/

namespace Eto.Triangle
noncomputable section
open scoped Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

def change (A B C : Matrix (D × D) (D × D) ℚ) (a b c : D × D) : ℚ :=
  ∑ i : D, ∑ j : D, ∑ k : D, A a (i,j) * B b (j,k) * C c (k,i)

private def block (B : Matrix (D × D) (D × D) ℚ) (b : D × D) :
    Matrix (D × D) (D × D) ℚ :=
  Matrix.of fun ij kl => if ij.1 = kl.2 then B b (ij.2,kl.1) else 0

private theorem factor (A B C : Matrix (D × D) (D × D) ℚ) (b : D × D) :
    (Matrix.of fun a c => change A B C a b c) = A * (block B b * Cᵀ) := by
  ext a c
  simp [Matrix.mul_apply,Fintype.sum_prod_type,block,change,ite_mul,Finset.mul_sum,mul_assoc]

private theorem block_rank (B : Matrix (D × D) (D × D) ℚ)
    (hB : B.rank = Fintype.card (D × D)) (b : D × D) :
    Fintype.card D ≤ (block B b).rank := by
  have live : ∃ jk, B b jk ≠ 0 := by
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hB (fun _ => 1)
    by_contra! h
    have eq := congrFun hv b
    simp [Matrix.mulVec,dotProduct,h] at eq
  obtain ⟨⟨j,k⟩,hne⟩ := live
  have sub : (block B b).submatrix (fun i => (i,j)) (fun l => (k,l)) =
      B b (j,k) • (1 : Matrix D D ℚ) := by
    ext i l
    simp [block, Matrix.one_apply]
  have le := (block B b).rank_submatrix_le (fun i => (i,j)) (fun l => (k,l))
  rw [sub, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne),
    Matrix.rank_one] at le
  exact le

theorem slice_rank (A B C : Matrix (D × D) (D × D) ℚ)
    (hA : A.rank = Fintype.card (D × D)) (hB : B.rank = Fintype.card (D × D))
    (hC : C.rank = Fintype.card (D × D)) (b : D × D) :
    Fintype.card D ≤ (Matrix.of fun a c => change A B C a b c).rank := by
  rw [factor]
  have h := block_rank B hB b
  have right := Matrix.rank_mul_ge (block B b) Cᵀ
  have left := Matrix.rank_mul_ge A (block B b * Cᵀ)
  rw [Matrix.rank_transpose,hC] at right
  rw [hA] at left
  omega

end
end Eto.Triangle

#print axioms Eto.Triangle.slice_rank
