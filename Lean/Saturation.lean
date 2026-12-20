import Envelope
import SiteRank
import SiteInverse

/-! # A criterion on an arbitrary supply stated entirely in terms of ranks -/
namespace Eto
open Eto.Incidence
open scoped Classical
variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}

theorem OneStep.reverse (h : OneStep x y)
    (sat : ∀ p, Fintype.card (J p) ≤ (flatten {p} x).rank) : OneStep y x := by
  obtain ⟨M,hm⟩ := h
  have full (p) : (Matrix.of (M p)).rank = Fintype.card (J p) :=
    le_antisymm (Matrix.rank_le_card_width _)
      ((sat p).trans (OneStep.rank_map x y M hm p))
  choose L hL using fun p => full_columns (Matrix.of (M p)) (full p)
  exact OneStep.reverse_maps x y M hm (fun p => L p) hL

namespace WireTree
variable {R : Scheme P}

theorem Saturated.recover (sat : Saturated R y) : OneStep (envelope R y) y :=
  (factor R y).reverse sat

theorem Saturated.realize (sat : Saturated R y)
    (le : ∀ p, (flatten (R.below p) x).rank ≤ (flatten (R.below p) y).rank) :
    OneStep x y := (embed R le).trans sat.recover

theorem Saturated.one (sat : Saturated R y) (h : Dyadic x y) : OneStep x y :=
  sat.realize fun p => flatten_rank_le (R.below p) h

theorem Saturated.iff_cuts (sat : Saturated R y) :
    Dyadic x y ↔ ∀ p, (flatten (R.below p) x).rank ≤ (flatten (R.below p) y).rank := by
  let : Nonempty P := ⟨R.root⟩
  exact ⟨fun h p => flatten_rank_le (R.below p) h,fun le => (sat.realize le).dyadic⟩

theorem Saturated.iff_one (sat : Saturated R y) : Dyadic x y ↔ OneStep x y := by
  let : Nonempty P := ⟨R.root⟩
  exact ⟨sat.one,OneStep.dyadic⟩

theorem Saturated.iff_exact [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]
    (sat : Saturated R y) : Dyadic x y ↔ ExactRestriction x y := by
  let : Nonempty P := ⟨R.root⟩
  exact ⟨fun h => (sat.one h).exact_restriction,ExactRestriction.dyadic⟩

theorem Saturated.adl {F : Type} [Field F] [NumberField F]
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (sat : Saturated R (fun j => (u j : ℚ))) (h : ADL F t u) :
    OneStep (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) := by
  let : Nonempty P := ⟨R.root⟩
  exact sat.one (dyadic_iff_comparison.mpr h.comparison)

end WireTree
end Eto

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto.WireTree
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

theorem saturated_iff {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] (R : Scheme P)
    (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z)
    (sat : Saturated R (ι ∘ Y)) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ (tensor X,0) ≼ {(tensor Y,0)} := by
  refine ⟨fun h => ?_,fun a => a.mono (Set.subset_insert _ _)⟩
  have d := Eto.dyadic_iff_comparison.mpr
    (compareQ_iff_comparison.mp ((rational_order _ _).mp ((seed_order X Y).mpr h)))
  exact from_one X Y (sat.one d)

end Tensor.Arrays
