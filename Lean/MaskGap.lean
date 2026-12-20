import FullForward
import FullReverse
import MaskForward
import MaskReverse
import Envelope

/-! # The exact difference in the quantifiers on binary local maps -/
namespace Eto
open Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem two_mask_orders (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ ShortMasks t u) ∧
    (ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ FullMasks t u) :=
  ⟨⟨shortMasks_of_dyadic,ShortMasks.dyadic⟩, ⟨fullMasks_of_exact,FullMasks.exact⟩⟩

theorem two_cleared_orders {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j) :
    (Dyadic x y ↔ ShortMasks t u) ∧ (ExactRestriction x y ↔ FullMasks t u) := by
  have s : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔
      Blocked (cart I) t (cart J) u :=
    matrix_iff_cleared (a := 1) (b := 1) one_ne_zero one_ne_zero
      (fun _ => mul_one _) (fun _ => mul_one _)
  have tx : a • x = fun i => (t i:ℚ) := funext fun i => (mul_comm a _).trans (hx i)
  have uy : b • y = fun j => (u j:ℚ) := funext fun j => (mul_comm b _).trans (hy j)
  have r := Tensor.Arrays.rescale_iff x y ha hb
  rw [tx,uy] at r
  exact ⟨(matrix_iff_cleared ha hb hx hy).trans (s.symm.trans (two_mask_orders t u).1),
    r.trans (two_mask_orders t u).2⟩

def Promotion (I J : P → Type) [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] : Prop :=
  ∀ (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ), ShortMasks t u → FullMasks t u

theorem agreement_iff_promotion :
    (∀ (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ),
      Dyadic x y ↔ ExactRestriction x y) ↔ Promotion I J := by
  constructor
  · intro h t u test
    exact fullMasks_of_exact ((h _ _).mp test.dyadic)
  · intro h x y
    refine ⟨fun d => ?_,ExactRestriction.dyadic⟩
    obtain ⟨a,b,t,u,ha,hb,hx,hy,_⟩ := all_fields d
    have v := two_cleared_orders (t := t) (u := u) (x := x) (y := y)
      (a := a) (b := b) (by positivity) (by positivity) hx hy
    exact v.2.mpr (h t u (v.1.mp d))

end Eto

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto
open OAI.NumberTheory.Transcendence.TensorRate
local notation "Z" => (𝓞 ℚ)

theorem deletion_iff_promotion {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] :
    (∀ (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
      (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} → (tensor X,0) ≼ {(tensor Y,0)}) ↔
    Eto.Promotion I J := by
  rw [removal_iff_agreement, ← agreement_iff_promotion]
  have e (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
      BelowMod (obj x) (obj y) ↔ Eto.Dyadic x y :=
    (rational_order x y).trans (compareQ_iff_comparison.trans dyadic_iff_comparison.symm)
  simp only [e]
  rfl

end Tensor.Arrays
