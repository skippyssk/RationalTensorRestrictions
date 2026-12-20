import Flatten
import FlatDiagonal
import ActualOrder

/-!
# Every rational dyadic comparison decreases all flattening ranks

A bipartite tensor is a matrix. Exact local maps on the output and
input reduce its dyadic comparison to the comparison of two identity
matrices. The resulting dimension inequality then applies to any cut.
-/

namespace Eto.Incidence
noncomputable section
open Tensor.Actual

section TwoSites
variable {I J : Bool → Type}

/-- Pairing with the true coordinate first. -/
def pairIndex (I : Bool → Type) : I true × I false ≃ (∀ b, I b) where
  toFun u := Bool.rec (motive := I) u.2 u.1
  invFun a := (a true,a false)
  left_inv _ := rfl
  right_inv a := by funext b; cases b <;> rfl

def biMatrix (x : (∀ b, I b) → ℚ) : Matrix (I true) (I false) ℚ :=
  Matrix.of fun i j => x (pairIndex I (i,j))

@[simp] theorem biMatrix_entry (x : (∀ b, I b) → ℚ) (a : ∀ b, I b) :
    biMatrix x (a true) (a false) = x a :=
  congrArg x ((pairIndex I).apply_symm_apply a)

@[simp] theorem biMatrix_diag (d : ℕ) :
    biMatrix (I := fun _ : Bool => Fin d) (diagArray d) = 1 := by
  ext i j
  rw [biMatrix, Matrix.of_apply, diagArray_apply, Matrix.one_apply]
  rfl

variable [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

theorem biMatrix_res {x : (∀ b, I b) → ℚ} {y : (∀ b, J b) → ℚ}
    (L : Matrix (I true) (J true) ℚ) (R : Matrix (J false) (I false) ℚ)
    (h : L * biMatrix y * R = biMatrix x) :
    (obj y).Res (obj x) := by
  apply (obj_res_iff x y).mpr
  let M := Bool.rec (motive := fun b => I b → J b → ℚ)
    (fun i j => R j i) (fun i j => L i j)
  refine ⟨M,fun a => ?_⟩
  conv_lhs => rw [← biMatrix_entry x a, ← h]
  rw [Matrix.mul_apply, ← Equiv.sum_comp (pairIndex J), Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool]
  exact mul_right_comm _ _ _

theorem matrix_rank_le {x : (∀ b, I b) → ℚ} {y : (∀ b, J b) → ℚ}
    (h : Dyadic x y) : (biMatrix x).rank ≤ (biMatrix y).rank := by
  let d := (biMatrix x).rank
  let e := (biMatrix y).rank
  have below := (rational_order x y).mpr
    (compareQ_iff_comparison.mpr (comparison_of_dyadic h))
  obtain ⟨L,R,hx⟩ := (rank_factor (biMatrix x)).1
  obtain ⟨U,V,hy⟩ := (rank_factor (biMatrix y)).2
  have left : (obj x).Res (obj (I := fun _ : Bool => Fin d) (diagArray d)) :=
    biMatrix_res L R (hx.trans (biMatrix_diag d).symm)
  have right : (obj (I := fun _ : Bool => Fin e) (diagArray e)).Res (obj y) :=
    biMatrix_res U V (by rw [biMatrix_diag, Matrix.mul_one]; exact hy)
  apply diagonal_le
  exact dyadic_of_comparison (compareQ_iff_comparison.mp
    ((rational_order _ _).mp (below_res below left right)))

end TwoSites

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}

/-- Matrix of a tensor with row indices in S and column indices outside S. -/
def flatten (S : Finset P) (x : (∀ p, I p) → ℚ) : Matrix (Label I S) (Label I Sᶜ) ℚ :=
  biMatrix (I := sides I S) (two S x)

@[simp] theorem flatten_entry (S : Finset P) (x : (∀ p, I p) → ℚ) (a : ∀ p, I p) :
    flatten S x (fun p => a p.val) (fun p => a p.val) = x a :=
  (biMatrix_entry (I := sides I S) (two S x) ((joinSites I S).symm a)).trans (two_split S x a)

theorem flatten_rank_le [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    (S : Finset P) (h : Dyadic x y) :
    (flatten S x).rank ≤ (flatten S y).rank :=
  matrix_rank_le (grouped S h)

end
end Eto.Incidence

#print axioms Eto.Incidence.biMatrix_res
#print axioms Eto.Incidence.matrix_rank_le
#print axioms Eto.Incidence.flatten_entry
#print axioms Eto.Incidence.flatten_rank_le
