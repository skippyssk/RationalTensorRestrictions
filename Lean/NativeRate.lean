import ActualSeed
import FieldResult
import Regularized

/-! The weighted relation and the unrestricted number-field comparison
both preserve every closed upper cut of regularized support entropy. -/

open NumberField Eto.Support
namespace Tensor.Arrays
open TensorClass Bridge Actual
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
variable [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem price_support_rate
    (X : (∀ i,I i) → Z) (Y : (∀ i,J i) → Z)
    (h : (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)})
    (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p) {R : ℝ}
    (rate : RationalRate (ι ∘ Y) θ R) : RationalRate (ι ∘ X) θ R := by
  have below := (seed_order X Y).mpr h
  have d : Eto.Dyadic (ι ∘ X) (ι ∘ Y) :=
    Eto.dyadic_iff_comparison.mpr
      (compareQ_iff_comparison.mp ((rational_order _ _).mp below))
  exact rational_rate_mono d θ hs hθ rate

end Tensor.Arrays

namespace Eto

theorem ADL.support_rate {K : Type} [Field K] [NumberField K]
    {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : ADL K t u) (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    {R : ℝ} (rate : RateBound u θ R) : RateBound t θ R :=
  rate_mono (dyadic_iff_comparison.mpr h.comparison) θ hs hθ rate

end Eto

#print axioms Eto.Support.entry_pack
#print axioms Eto.Support.dyadic_power
#print axioms Eto.Support.Upper.relabel
#print axioms Eto.Support.basis_relabel
#print axioms Eto.Support.SignedBound.expansion
#print axioms Eto.Support.Expansion.relabel
#print axioms Eto.Support.rate_mono
#print axioms Eto.Support.rational_rate_cleared
#print axioms Eto.Support.rational_rate_mono
#print axioms Tensor.Arrays.price_support_rate
#print axioms Eto.ADL.support_rate
