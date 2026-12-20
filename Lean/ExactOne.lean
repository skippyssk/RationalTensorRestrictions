import Ordinary
import PairExact

/-!
# One rational restriction suffices for both comparisons

A single family of local maps gives a single copy at every tensor power.
For the dyadic comparison we use the restriction theorem on the native
Cartesian layouts, which also handles rational denominators.
-/
namespace Eto
open Tensor.Actual
open OAI.NumberTheory.RankCircuits.Modular
open Filter

variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p, Fintype (J p)]

def OneStep (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) : Prop :=
  ∃ M : ∀ p, I p → J p → ℚ, ∀ a, x a = ∑ b, y b * ∏ p, M p (a p) (b p)

namespace OneStep
variable {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}

theorem exact_restriction (h : OneStep x y) : ExactRestriction x y := by
  obtain ⟨M,eq⟩ := h
  intro ε hε
  filter_upwards with n
  refine ⟨Unit, inferInstance, fun _ p a b => ∏ i, M p (a i) (b i), ?_, ?_⟩
  · simpa using Real.one_le_exp (show 0 ≤ ε * (n : ℝ) by positivity)
  intro a
  simp only [eq, Fintype.prod_sum, Finset.prod_mul_distrib, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm, Finset.prod_comm]

variable [Nonempty P] [∀ p, Fintype (I p)]

theorem obj_res (h : OneStep x y) : (obj y).Res (obj x) := by
  obtain ⟨M,eq⟩ := h
  refine (obj_res_iff x y).mpr ⟨M, fun a => (eq a).trans ?_⟩
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dyadic (h : OneStep x y) : Dyadic x y :=
  dyadic_of_comparison (Comparison.of_res h.obj_res)

theorem exact_iff (h : OneStep x y) : Dyadic x y ↔ ExactRestriction x y :=
  ⟨fun _ => h.exact_restriction, fun _ => h.dyadic⟩

end OneStep
end Eto

namespace Tensor.Arrays
open NumberField TensorClass
local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem from_one (X : (∀ p, I p) → Z) (Y : (∀ p, J p) → Z)
    (h : Eto.OneStep (ι ∘ X) (ι ∘ Y)) :
    (tensor X,0) ≼ {(tensor Y,0)} := by
  rw [singleton_iff_exact, exact_iff_ordinary]
  exact h.exact_restriction

theorem one_iff (X : (∀ p, I p) → Z) (Y : (∀ p, J p) → Z)
    (h : Eto.OneStep (ι ∘ X) (ι ∘ Y)) :
    (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} ↔ (tensor X,0) ≼ {(tensor Y,0)} :=
  ⟨fun _ => from_one X Y h, fun a => a.mono (Set.subset_insert _ _)⟩

end Tensor.Arrays
