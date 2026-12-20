/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualPriceSystem
import ActualPrice
import ActualMenu

/-!
Full rational log-prices and integral weighted functionals, for an arbitrary
set of sites. Both spaces carry the topology of pointwise convergence.
-/
open NumberField
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section
local notation "Z" => (𝓞 ℚ)
variable {P : Type}

theorem price_finite [Finite P] [Nonempty P] (p : Obj ℚ P → ℝ) :
    IsPrice p ↔ ModScale p :=
  ⟨modScale_of_isPrice,isPrice_of_modScale⟩

theorem price_system (p : Obj ℚ P → ℝ) : IsPrice p ↔ IsModRates p :=
  price_iff_system price_finite p

theorem price_iff [Nonempty P] (p : Obj ℚ P → ℝ) :
    IsPrice p ↔ ∃! F : Functional Z P, Compatible F p :=
  (price_system p).trans (system_iff p)

attribute [local instance] siteTopology

def systemPrice (P : Type) : Systems P ≃ₜ Price ℚ P where
  toFun p := ⟨p.val,(price_system _).mpr p.property⟩
  invFun p := ⟨p.val,(price_system _).mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    unfold Price
    exact continuous_subtype_val.subtype_mk _
  continuous_invFun := by
    unfold Price
    exact continuous_subtype_val.subtype_mk _

def allSystems (P : Type) : Functional Z P ≃ₜ Systems P := by
  classical
  exact if hp : Nonempty P then systemHomeomorph P
    else
      let _ : IsEmpty P := not_nonempty_iff.mp hp
      ⟨emptyEquiv P,continuous_const,continuous_const⟩

/-- The complete price correspondence. There are no hypotheses on the
site set and no assumed price laws or spectral comparison instances. -/
def priceHomeomorph (P : Type) : Functional Z P ≃ₜ Price ℚ P :=
  (allSystems P).trans (systemPrice P)

/-- The price of any finite test is obtained by pulling back the
functional to the sites of the test, with repetitions allowed. -/
theorem price_test [Nonempty P] (F : Functional Z P)
    {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] (f : Q → P) (x : Obj ℚ Q) :
    (priceHomeomorph P F) (Obj.map f x) = (scaleEquiv Q (F.comap f)).val x := by
  classical
  change (allSystems P F).val (Obj.map f x) = _
  unfold allSystems
  rw [dite_eq_left (inferInstance : Nonempty P)]
  exact (systemEquiv_spec F f x).symm

theorem price_finite_spec [Fintype P] [Nonempty P] [DecidableEq P] (F : Functional Z P) :
    Matches F (priceHomeomorph P F).val := by
  have he : (priceHomeomorph P F).val = (scaleEquiv P F).val := by
    funext x
    simpa only [Obj.map_id,Functional.comap_id] using price_test F id x
  rw [he]
  exact scaleEquiv_spec F

end
end Tensor.Actual
