import TreeImage
import TreeRank
import TreeSum
import TreeLocal
import TreePath
import FieldResult
import NativePair

/-!
# Exact deletion on arbitrary rooted trees of wires

Each physical site may have arbitrary degree. Edge dimensions enter
only through the ranks of the corresponding subtree flattenings.
-/
namespace Eto.WireTree
open Eto.Incidence
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] (R : Scheme P)
    {I K : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (K p)]
    {x : (∀ p,I p) → ℚ}

def Fits (x : (∀ p,I p) → ℚ) (K : P → Type) [∀ p, Fintype (K p)] :=
  ∀ p, (flatten (R.below p) x).rank ≤ Fintype.card (K p)

theorem build (hr : Fintype.card (K R.root) = 1) (fit : Fits R x K) :
    OneStep x (net R K) := by
  obtain ⟨F⟩ := frame R K x hr fit
  refine exact_net R x F.localMap fun a => ?_
  exact (F.root a).symm.trans (contract R (fun p => F.localMap p (a p))
    (fun p => F.U p (fun j => a j.val)) (F.recurrence a))

theorem necessary (h : Dyadic x (net R K)) : Fits R x K :=
  fun p => (flatten_rank_le (R.below p) h).trans (rank_le R K p)

theorem one (hr : Fintype.card (K R.root) = 1) (h : Dyadic x (net R K)) :
    OneStep x (net R K) :=
  build R hr (necessary R h)

theorem iff_fits (hr : Fintype.card (K R.root) = 1) :
    Dyadic x (net R K) ↔ Fits R x K := by
  let : Nonempty P := ⟨R.root⟩
  exact ⟨necessary R,fun h => (build R hr h).dyadic⟩

theorem iff_one (hr : Fintype.card (K R.root) = 1) :
    Dyadic x (net R K) ↔ OneStep x (net R K) := by
  let : Nonempty P := ⟨R.root⟩
  exact ⟨one R hr,OneStep.dyadic⟩

theorem exact_of_tree (hr : Fintype.card (K R.root) = 1) (h : Dyadic x (net R K)) :
    ExactRestriction x (net R K) := (one R hr h).exact_restriction

theorem adl {F : Type} [Field F] [NumberField F] {t : (∀ p,I p) → ℤ}
    (hr : Fintype.card (K R.root) = 1) {u : (∀ p,Port R K p) → ℤ}
    (hu : ∀ b, (u b : ℚ) = net R K b) (h : ADL F t u) :
    OneStep (fun i => (t i : ℚ)) (net R K) := by
  let : Nonempty P := ⟨R.root⟩
  exact one R hr (show Dyadic _ (net R K) by
    rw [← funext hu]
    exact dyadic_iff_comparison.mpr h.comparison)

theorem path_test {n : ℕ} {D A : Fin (n+1) → Type}
    [∀ p,Fintype (D p)] [∀ p,Fintype (A p)]
    (y : (∀ p,D p) → ℚ) (hr : Fintype.card (A 0) = 1) :
    Dyadic y (net (path n) A) ↔
      ∀ i, (flatten (Finset.univ.filter (fun j => i ≤ j)) y).rank ≤ Fintype.card (A i) :=
  iff_fits (path n) hr

end
end Eto.WireTree

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto.WireTree
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)

theorem tree_iff {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I K : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (K p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (K p)] (R : Scheme P)
    (hr : Fintype.card (K R.root) = 1)
    (X : (∀ p,I p) → Z) (Y : (∀ p,Port R K p) → Z)
    (hy : (ι ∘ Y) = net R K) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ (tensor X,0) ≼ {(tensor Y,0)} := by
  refine ⟨fun h => ?_,fun a => a.mono (Set.subset_insert _ _)⟩
  have d := Eto.dyadic_iff_comparison.mpr
    (compareQ_iff_comparison.mp ((rational_order _ _).mp ((seed_order X Y).mpr h)))
  apply from_one X Y
  rw [hy] at d ⊢
  exact Eto.WireTree.one R hr d

end Tensor.Arrays
