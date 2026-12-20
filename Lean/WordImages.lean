import Monomial

/-!
# Reindexing the supply in any complex product basis

Each summand is a tensor product of integer local maps applied to a
power of the original tensor. The supplied expansion of a single copy
may be rectangular and need not be a basis.
-/
namespace Eto.Support
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}

abbrev Grid (A : P → Type) (n : ℕ) := ∀ p, Fin n → A p

def transpose (A : P → Type) (n : ℕ) : Grid A n ≃ Words A n :=
  ⟨fun w i p => w p i,fun w p i => w i p,fun _ => rfl,fun _ => rfl⟩

def amplitude (Y : (∀ p,A p) → ℂ) (a : Grid A n) : ℂ :=
  ∏ i, Y (fun p => a p i)

omit [∀ p, Fintype (J p)] in
theorem power_expansion (u : (∀ p,J p) → ℤ) (Y : (∀ p,A p) → ℂ)
    (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    (s : Grid J n) :
    ((tpow u n (transpose J n s) : ℤ) : ℂ) =
      ∑ a : Grid A n, amplitude Y a * ∏ p, ∏ i, V p (a p i) (s p i) := by
  simp only [tpow_apply,Int.cast_prod,hu,Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (transpose A n) _ _ fun a => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun p i => V p (a p i) (s p i))]
  rfl

theorem image_expansion (u : (∀ p,J p) → ℤ) (Y : (∀ p,A p) → ℂ)
    (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    (N : KMatrix ℤ I J n) (x : Grid I n) :
    (∑ y : Words J n, ((tpow u n y : ℤ) : ℂ) *
        ∏ p, (N p (x p) (fun i => y i p) : ℂ)) =
      ∑ a : Grid A n, amplitude Y a * ∏ p, imageWord (N p) (V p) (a p) (x p) := by
  rw [← Equiv.sum_comp (transpose J n) (fun y => ((tpow u n y : ℤ) : ℂ) *
        ∏ p, (N p (x p) (fun i => y i p) : ℂ))]
  simp only [power_expansion u Y V hu, Finset.sum_mul, imageWord, Fintype.prod_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc, mul_comm (∏ p, ∏ i, V p (a p i) (s p i))]
  rfl

end
end Eto.Support
