import TrainTest
import Mathlib.Logic.Equiv.Fin.Basic

/-! Tensoring a matrix test on independent blocks raises both ranks to powers. -/

namespace Eto.Trains
open OAI.NumberTheory.Transcendence.Tensor
open Eto.Incidence

section Product

variable {K : Type} [Fintype K] [DecidableEq K] {B D F : K → Type}

def productM (M : ∀ k, Matrix (B k) (D k) ℚ) :
    Matrix (∀ k, B k) (∀ k, D k) ℚ :=
  Matrix.of fun i j => ∏ k, M k (i k) (j k)

private theorem productM_mul [∀ k, Fintype (D k)] (M : ∀ k, Matrix (B k) (D k) ℚ)
    (N : ∀ k, Matrix (D k) (F k) ℚ) :
    productM M * productM N = productM (fun k => M k * N k) := by
  ext i j
  simp only [productM, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

omit [DecidableEq K] in
private theorem productM_one [∀ k, DecidableEq (B k)] :
    productM (fun k => (1 : Matrix (B k) (B k) ℚ)) = 1 := by
  ext i j
  simp only [productM, Matrix.of_apply, Matrix.one_apply, Finset.prod_boole,
    Finset.mem_univ, forall_true_left, funext_iff]

theorem productM_rank [∀ k, Fintype (B k)] [∀ k, Fintype (D k)]
    (M : ∀ k, Matrix (B k) (D k) ℚ) :
    (productM M).rank = ∏ k, (M k).rank := by
  classical
  choose U V h using fun k => (rank_factor (M k)).2
  choose L R g using fun k => (rank_factor (M k)).1
  apply le_antisymm
  · have eq : productM U * productM V = productM M := by
      rw [productM_mul]; simp_rw [h]
    rw [← eq]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((productM U).rank_le_card_width.trans (by simp [Fintype.card_pi]))
  · have eq : productM L * productM M * productM R = 1 := by
      rw [productM_mul, productM_mul]
      simp_rw [g]
      exact productM_one
    have e := (Matrix.rank_mul_le_left (productM L * productM M) (productM R)).trans
      (Matrix.rank_mul_le_right _ _)
    rwa [eq, Matrix.rank_one, Fintype.card_pi, show
      (∏ k, Fintype.card (Fin (M k).rank)) = ∏ k, (M k).rank by simp] at e

end Product

variable {B D X : Type} [Fintype B] [Fintype D] [Fintype X] {d n : ℕ}

def group (n d : ℕ) (X : Type) : (Fin (n*d) → X) ≃ (Fin n → Fin d → X) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl X)).trans (Equiv.curry _ _ _)

/-- Independent tensor blocks receive arbitrary, possibly different letters. -/
def sequence (w : Fin d → X → ℤ) (x : Fin d → X) : ℤ := ∏ i, w i (x i)

def repeatTest (n : ℕ) (A : B → D → (Fin d → X) → ℤ)
    (b : Fin n → B) (j : Fin n → D) (x : Fin (n*d) → X) : ℤ :=
  ∏ k, A (b k) (j k) (group n d X x k)

theorem repeat_rank (A : B → D → (Fin d → X) → ℤ) (w : Fin (n*d) → X → ℤ) :
    (out (repeatTest n A) (sequence w)).rank =
      ∏ k : Fin n, (out A (sequence (group n d _ w k))).rank := by
  let M (k : Fin n) := out A (sequence (group n d _ w k))
  suffices out (repeatTest n A) (sequence w) =
      productM (B := fun _ => B) (D := fun _ => D) M by
    rw [this, productM_rank]
  ext i j
  change ((∑ x, repeatTest n A i j x * sequence w x : ℤ) : ℚ) =
    ∏ k, ((∑ y, A (i k) (j k) y * sequence (group n d _ w k) y : ℤ) : ℚ)
  rw [← Int.cast_prod, Fintype.prod_sum]
  apply congrArg (Int.cast (R := ℚ))
  refine Fintype.sum_equiv (group n d X) _ _ fun x => ?_
  rw [Finset.prod_mul_distrib]
  unfold repeatTest
  apply congrArg (_ * ·)
  unfold sequence
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin n × Fin d ≃ Fin (n*d)), Fintype.prod_prod_type]
  rfl

theorem repeat_same (n : ℕ) (A : B → D → (Fin d → X) → ℤ) (v : X → ℤ) :
    (out (repeatTest n A) (tpow v (n*d))).rank = (out A (tpow v d)).rank ^ n := by
  have r := repeat_rank A (fun _ : Fin (n*d) => v)
  change (out (repeatTest n A) (tpow v (n*d))).rank =
      ∏ _k : Fin n, (out A (tpow v d)).rank at r
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using r

end Eto.Trains

#print axioms Eto.Trains.repeat_rank
#print axioms Eto.Trains.repeat_same
