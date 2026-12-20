import FiniteWindow
import Window
import WindowRate
import WindowFront
import MaskGap

/-! Both comparisons with exactly the same group, colors, range of degrees,
and sufficiently-large-block quantifier. The only difference is height. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

open Filter

private theorem overhead {q d b c L : ℕ} (hd : 0 < d) (hb : b < q) :
    L*(d*q+b) + c*q*d ≤ (2*L+c)*q*d := by
  have a : b ≤ d*q := hb.le.trans (Nat.le_mul_of_pos_left _ hd)
  calc
    _ ≤ L*(d*q+d*q) + c*q*d := by gcongr
    _ = _ := by ring

variable [∀ p,Nonempty (I p)]

theorem short_of_band (h : BoundedBand t u) : ShortMasks t u := by
  intro L ε he
  let c := letters I+2
  obtain ⟨r,N,rpos,_,cost⟩ := window_rate (letters I) (Fintype.card P) ε he
  let R := (c+2)*2*r
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨M,good⟩ := eventually_atTop.mp (h R (2*L+c) hr)
  filter_upwards [window I (max (max N M) R)] with n hn
  obtain ⟨q,d,b,big,hq,size,sz,hb,rfl⟩ := hn
  have hd : 0 < d := lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) size
  have block := perm_masks (b := c) rpos (show R ≤ q by omega) hd size sz
    (overhead (L := L) (c := c) hd hb) (good q (by omega) d ⟨size,sz⟩)
  obtain ⟨W,fW,A,cnt,binary,det⟩ := block.suffix (Nat.mul_pos hd hq) b
  have card : letters I ^ q ≤ d := by
    unfold degree Words at size
    rwa [Fintype.card_fun,Fintype.card_fin] at size
  exact ⟨W,fW,A,(Nat.cast_le.mpr cnt).trans (cost q d b (by omega) hd hb card),binary,det⟩

variable [Nonempty P]

theorem dyadic_iff_boundedBand :
    Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ BoundedBand t u :=
  ⟨boundedBand_of_dyadic,fun h => (short_of_band h).dyadic⟩

def Upgrade (I J : P → Type) [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] : Prop :=
  ∀ (x : (∀ p,I p) → ℤ) (y : (∀ p,J p) → ℤ), BoundedBand x y → FullBand x y

variable [∀ p,Nonempty (J p)]

theorem upgrade_iff_promotion : Upgrade I J ↔ Promotion I J := by
  constructor
  · intro h x y short
    exact fullMasks_of_exact (exact_iff_fullBand.mpr (h x y (boundedBand_of_dyadic short.dyadic)))
  · intro h x y small
    exact exact_iff_fullBand.mp (h x y (short_of_band small)).exact

theorem q47_iff_upgrade :
    (∀ (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ),
      Dyadic x y ↔ ExactRestriction x y) ↔ Upgrade I J :=
  agreement_iff_promotion.trans upgrade_iff_promotion.symm

theorem separating_pair :
    (Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ∧
      ¬ ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ))) ↔
    (BoundedBand t u ∧ ¬ FullBand t u) := by
  rw [dyadic_iff_boundedBand,exact_iff_fullBand]

end
end Eto.PermTest

namespace Tensor.Arrays
open NumberField TensorClass Bridge Actual Eto
local notation "Z" => (𝓞 ℚ)

theorem deletion_iff_permutation_upgrade {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] :
    (∀ (X : (∀ p,I p) → Z) (Y : (∀ p,J p) → Z),
      (tensor X,0) ≼ {(tensor X,1),(tensor Y,0)} → (tensor X,0) ≼ {(tensor Y,0)}) ↔
    Eto.PermTest.Upgrade I J :=
  deletion_iff_promotion.trans Eto.PermTest.upgrade_iff_promotion.symm

end Tensor.Arrays

#print axioms Eto.PermTest.dyadic_iff_boundedBand
#print axioms Eto.PermTest.q47_iff_upgrade
#print axioms Eto.PermTest.separating_pair
#print axioms Tensor.Arrays.deletion_iff_permutation_upgrade
