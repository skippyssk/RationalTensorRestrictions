import EntropyTransfer

/-! Grouping any finite set of sites commutes with applying a product of
local matrices and expanding in the given complex vectors. -/

namespace Eto.Incidence
noncomputable section
open Eto.Support

variable {P : Type} {I J A : P → Type} {n : ℕ}

abbrev Label (I : P → Type) (S : Finset P) := ∀ p : ↥S, I p.val

def restrictWord (S : Finset P) (x : Grid I n) : Fin n → Label I S :=
  fun i p => x p.val i

def blockMap (S : Finset P) (N : SiteMatrices I J n)
    (x : Fin n → Label I S) (y : Fin n → Label J S) : ℤ :=
  ∏ p : ↥S, N p.val (fun i => x i p) (fun i => y i p)

def blockV (S : Finset P) (V : ∀ p, A p → J p → ℂ)
    (a : Label A S) (j : Label J S) : ℂ :=
  ∏ p : ↥S, V p.val (a p) (j p)

theorem block_image [DecidableEq P] [∀ p, Fintype (J p)]
    (S : Finset P) (N : SiteMatrices I J n) (V : ∀ p, A p → J p → ℂ)
    (w : Grid A n) (x : Grid I n) :
    imageWord (blockMap S N) (blockV S V) (restrictWord S w) (restrictWord S x) =
      ∏ p ∈ S, imageWord (N p) (V p) (w p) (x p) := by
  unfold imageWord
  rw [Finset.prod_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl), Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (transpose (fun p : ↥S => J p.val) n) _ _ fun y => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm
    (f := fun (p : ↥S) i => V p.val (w p.val i) (y p i))]
  unfold blockMap
  rw [Int.cast_prod]
  rfl

theorem block_bound [Fintype P] (S : Finset P) (N : SiteMatrices I J n) {H : ℕ}
    (h : ∀ p x y, |N p x y| ≤ (2:ℤ)^(H*n)) (x y) :
    |blockMap S N x y| ≤ (2:ℤ)^((H*Fintype.card P)*n) := by
  unfold blockMap
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun p _ => h p.val (fun i => x i p) (fun i => y i p))).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul, mul_right_comm]
  exact pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left H (Finset.card_le_univ S)))

end
end Eto.Incidence

#print axioms Eto.Incidence.block_image
#print axioms Eto.Incidence.block_bound
