import Ordinary
import PairRational

/-! Direct bridge to the weighted and singleton predicates over the
ring of integers of the rationals. The target carries a two-site
diagonal tensor. All other legs of the supply remain unrestricted. -/
open NumberField Filter Real
namespace Tensor.Arrays
open TensorClass Bridge Actual
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P D : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable [Fintype D] [DecidableEq D]
variable {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
variable [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

/-- In this family a price-one alternative can be deleted. -/
theorem remove_pair (p q : P) (hpq : p ≠ q) (f : I p → D) (g : I q → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (X : (∀ i,I i) → Z) (Y : (∀ i,J i) → Z)
    (hx : ∀ x, ι (X x) = (Eto.PairTarget p q f g x : ℚ))
    (h : (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)}) :
    (tensor X,0) ≼ {(tensor Y,0)} := by
  have below := (seed_order X Y).mpr h
  have d : Eto.Dyadic (ι ∘ X) (ι ∘ Y) :=
    Eto.dyadic_iff_comparison.mpr
      (compareQ_iff_comparison.mp ((rational_order _ _).mp below))
  have eq : ι ∘ X = fun x => (Eto.PairTarget p q f g x : ℚ) := funext hx
  rw [singleton_iff_exact,exact_iff_ordinary,eq]
  rw [eq] at d
  exact Eto.pair_exact p q hpq f g hf hg (fun _ => Classical.arbitrary _) _ d

theorem pair_iff (p q : P) (hpq : p ≠ q) (f : I p → D) (g : I q → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (X : (∀ i,I i) → Z) (Y : (∀ i,J i) → Z)
    (hx : ∀ x, ι (X x) = (Eto.PairTarget p q f g x : ℚ)) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ (tensor X,0) ≼ {(tensor Y,0)} :=
  ⟨remove_pair p q hpq f g hf hg X Y hx,fun h => h.mono (Set.subset_insert _ _)⟩

end Tensor.Arrays

#print axioms Tensor.Arrays.remove_pair
#print axioms Tensor.Arrays.pair_iff
