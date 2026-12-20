import WordImages
import Rows
import Kill
import IntegralPower

/-!
# From two errors to exact support containment

A supported output label in the signed basis has a supported input
label with all coordinate levels at least as large. The sign tests see
the original integer target exactly even though the representation of
the approximant may use an arbitrary complex change of input basis.
-/
namespace Eto.Support
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}


def entry (t : (∀ p,I p) → ℤ) (x : Grid I n) : ℤ :=
  ∏ i, t (fun p => x p i)

def tested [∀ p, Fintype (I p)] (t : (∀ p,I p) → ℤ)
    (b : ∀ p, (Fin n → I p) → (Fin n → I p) → ℤ) (e : Grid I n) : ℤ :=
  ∑ x : Grid I n, (∏ p, b p (e p) (x p)) * entry t x

def approximate {W : Type} [Fintype W] (u : (∀ p,J p) → ℤ)
    (α : W → ℚ) (N : W → SiteMatrices I J n) (x : Grid I n) : ℚ :=
  ∑ j, α j * ∑ y : Words J n, ((tpow u n y : ℤ) : ℚ) *
    ∏ p, (N j p (x p) (fun i => y i p) : ℚ)

variable {W : Type} [Fintype W] [∀ p, Fintype (I p)]

theorem supported (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ)
    {a k q : ℕ} (size : Fintype.card (Grid I n) ≤ 2^a)
    (bound : ∀ x : Grid I n, |entry t x| ≤ (2:ℤ)^k)
    (bits : a+k < q) (α : W → ℚ) (N : W → SiteMatrices I J n)
    (err : ∀ x, Error q ((entry t x : ℚ) - approximate u α N x))
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    (r : ∀ p, (Fin n → A p) → ℕ)
    (b : ∀ p, (Fin n → I p) → (Fin n → I p) → ℤ)
    (l : ∀ p, (Fin n → I p) → ℕ) (hb : ∀ p i x, |b p i x| ≤ 1)
    (hz : ∀ p i j w, r p w < l p i →
      ∑ x, (b p i x : ℂ) * imageWord (N j p) (V p) w x = 0)
    (e : Grid I n) (he : tested t b e ≠ 0) :
    ∃ w : Grid A n, amplitude Y w ≠ 0 ∧ ∀ p, l p (e p) ≤ r p (w p) := by
  classical
  let R (j : W) (w : Grid A n) : ℂ := (α j : ℂ) * amplitude Y w
  let M := fun j p => imageWord (N j p) (V p)
  have rep (x : Grid I n) : (approximate u α N x : ℂ) =
      ∑ j, ∑ w : Grid A n, R j w * ∏ p, M j p (w p) (x p) := by
    unfold approximate
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [image_expansion u Y V hu (N j) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  by_contra! bad
  apply he
  refine kill (entry t) (approximate u α N) size bound bits err R M rep
    (fun p => b p (e p)) (fun p => hb p _) ?_
  intro j w hw
  obtain ⟨p,hp⟩ := bad w (right_ne_zero_of_mul hw)
  exact ⟨p,hz p _ _ _ hp⟩

end
end Eto.Support
