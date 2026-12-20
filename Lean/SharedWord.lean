import Gluing
import BoundaryRows

/-! # A common supply word for all groups, including crossing groups -/
namespace Eto.Incidence
open scoped Classical
open Eto.Support Filter OAI.NumberTheory.RankCircuits.Modular
noncomputable section
variable {P G : Type} [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p,Fintype (A p)]
variable {n : ℕ} (S : G → Finset P)

def score (t : (∀ p,I p) → ℤ) (b : RowList S I n)
    (e : ∀ g, GroupWord S I n g) : ℤ :=
  ∑ x : Grid I n, Overlap.joint (fun g => restrictWord (S g)) b e x * entry t x

variable {W : Type} [Fintype W]

set_option maxHeartbeats 1200000 in
theorem shared_word [Nonempty G] (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ)
    {a k q : ℕ} (size : Fintype.card (Grid I n) ≤ 2^a)
    (bound : ∀ x : Grid I n, |entry t x| ≤ (2:ℤ)^k)
    (bits : a+k < q) (α : W → ℚ) (N : W → SiteMatrices I J n)
    (err : ∀ x, Error q ((entry t x : ℚ) - approximate u α N x))
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    (r : ∀ g, GroupWord S A n g → ℕ)
    (b : RowList S I n)
    (l : ∀ g, GroupWord S I n g → ℕ) (hb : ∀ g i x, |b g i x| ≤ 1)
    (hz : ∀ g i j w, r g w < l g i → tagged (traceOn S g)
      (fun d => (b g i d : ℂ) * imageWord (blockMap (S g) (N j)) (blockV (S g) V) w d))
    (e : ∀ g, GroupWord S I n g) (he : score S t b e ≠ 0) :
    ∃ w : Grid A n, amplitude Y w ≠ 0 ∧ ∀ g, l g (e g) ≤ r g (restrictWord (S g) w) := by
  let F : W × Grid A n → Grid I n → ℂ :=
    fun jw => piece (N jw.1) V jw.2 ((α jw.1 : ℂ) * amplitude Y jw.2)
  have rep (x : Grid I n) : (approximate u α N x : ℂ) = ∑ jw, F jw x := by
    unfold approximate
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [image_expansion u Y V hu (N j) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => (mul_assoc _ _ _).symm
  by_contra! bad
  apply he
  refine Overlap.detect_complex (fun g => restrictWord (S g)) (fun g => restrictWord (S g)ᶜ)
    b e (entry t) (approximate u α N) F size bound bits err rep hb ?_
  rintro ⟨j,w⟩
  by_cases hw : amplitude Y w = 0
  · refine ⟨Classical.arbitrary G,fun y => ?_⟩
    simp [F,piece,hw]
  obtain ⟨g,hg⟩ := bad w hw
  exact ⟨g,glued S (N j) V w _ b e g (hz g (e g) j _ hg)⟩

end
end Eto.Incidence
