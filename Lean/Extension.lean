import NativePair
import FieldResult

/-!
# Changing the target within an ordinary equivalence class

Any demand interchangeable with a diagonal pair at asymptotic rate one
admits the same price-one deletion. The two conversions can be chosen
without reference to the supply. This applies even if neither conversion
exists in one copy.
-/

open NumberField
namespace Tensor.Arrays
open TensorClass Bridge Actual
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

variable {P D : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable [Fintype D] [DecidableEq D]
variable {I J A : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] [∀ p,Fintype (A p)]
variable [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] [∀ p,Nonempty (A p)]

theorem remove_equivalent_pair
    (p q : P) (hpq : p ≠ q) (f : A p → D) (g : A q → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (C : (∀ i,A i) → Z) (hc : ∀ x, ι (C x) = (Eto.PairTarget p q f g x : ℚ))
    (X : (∀ i,I i) → Z) (Y : (∀ i,J i) → Z)
    (toX : (tensor X,0) ≼ {(tensor C,0)}) (toC : (tensor C,0) ≼ {(tensor X,0)})
    (h : (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)}) :
    (tensor X,0) ≼ {(tensor Y,0)} := by
  have a := (object_order _ _).mp ((seed_order C X).mpr
    (toC.mono (Set.subset_insert _ _)))
  have b := (object_order _ _).mp ((seed_order X Y).mpr h)
  have d := (seed_order C Y).mp ((object_order _ _).mpr (a.trans b))
  have exactC := remove_pair p q hpq f g hf hg C Y hc d
  refine toX.trans ?_
  rintro _ (rfl : _ = _)
  exact exactC

theorem price_iff_number_field
    (K : Type) [Field K] [NumberField K]
    (X : (∀ i,I i) → Z) (Y : (∀ i,J i) → Z)
    (t : (∀ i,I i) → ℤ) (u : (∀ i,J i) → ℤ)
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, ι (X i) * a = t i) (hy : ∀ j, ι (Y j) * b = u j) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ Eto.ADL K t u := by
  rw [← seed_order, rational_order, compareQ_iff_comparison, ← Eto.dyadic_iff_comparison]
  exact Eto.matrix_iff_adl K ha hb hx hy

end Tensor.Arrays

namespace Eto.Example
open OAI.NumberTheory.RankCircuits.Modular

/-- Arbitrary precision at one length does not force a rank-one
approximation to have the same rank as the two-dimensional identity. -/
theorem single_length (b : ℕ) :
    (∃ f g : Bool → ℚ, ∀ x y, Error b ((if x = y then 1 else 0) - f x * g y)) ∧
    ¬ (∃ f g : Bool → ℚ, ∀ x y, (if x = y then 1 else 0) = f x * g y) := by
  constructor
  · refine ⟨(fun x => if x then 2^b else 1),
      (fun y => if y then ((2:ℚ)^b)⁻¹ else 1),?_⟩
    intro x y
    have pos : 0 < (2:ℚ)^b := by positivity
    cases x <;> cases y
    · exact ⟨0,by simp [inv_nonneg.mpr pos.le]⟩
    · exact ⟨0,by simp [abs_of_pos pos]⟩
    · exact ⟨-1,by simp [inv_nonneg.mpr pos.le]⟩
    · exact ⟨0,by simp [inv_nonneg.mpr pos.le]⟩
  · rintro ⟨f,g,h⟩
    have eq : (f false * g false) * (f true * g true) =
        (f false * g true) * (f true * g false) := by ring
    simp only [← h] at eq
    norm_num at eq

end Eto.Example

#print axioms Tensor.Arrays.remove_equivalent_pair
#print axioms Tensor.Arrays.price_iff_number_field
#print axioms Eto.Example.single_length
