import SelectRow
import Multisum

/-! Polarize all the fresh local matrices simultaneously. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} {d q r k : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

variable [∀ p,Fintype (J p)] {C : Type}

def part (f : (Fin d → Words I q) → ℤ) (u : (∀ p,J p) → ℤ)
    (x : Fin d → Words I q) (y : Fin d → Words J q) (c : Fin d → C)
    (b : P → Fin d → C) (g : P → Fin d → Fin d) : ℤ :=
  if ∀ p i, b p (g p i) = c i then f (moved g x) * tpow (tpow u q) d (moved g y) else 0

theorem image_value (u : (∀ p,J p) → ℤ)
    (x : Fin d → Words I q) (y : Fin d → Words J q) (c : Fin d → C)
    (b : P → Fin d → C) (S : Finset (P × Fin d)) (w : Fin d → Words I q) :
    value (contract u) (masks x y b S ∘ c) w =
      ∑ g : P → Fin d → Fin d, if (∀ p i, (p,g p i) ∈ S) ∧ (∀ p i, b p (g p i) = c i) ∧
        moved g x = w then tpow (tpow u q) d (moved g y) else 0 := by
  refine (expand (fun (_ : Fin d) z => tpow u q z)
    (fun p i z j => pick x y b S (c i) p (fun a => w i a p) (fun a => z a p) j)).trans ?_
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single_of_mem (moved g y) (mem_univ _)]
  · simp only [selected, and_true, mul_ite, mul_one, mul_zero]
    rfl
  · intro z _ ne
    simp [selected, Ne.symm ne]

variable [∀ p,Fintype (I p)]

theorem polar_sum (f : (Fin d → Words I q) → ℤ) (u : (∀ p,J p) → ℤ)
    (x : Fin d → Words I q) (y : Fin d → Words J q) (c : Fin d → C)
    (b : P → Fin d → C) (S : Finset (P × Fin d)) :
    ∑ w, f w * value (contract u) (masks x y b S ∘ c) w =
      ∑ g : P → Fin d → Fin d, if ∀ p i, (p,g p i) ∈ S then part f u x y c b g else 0 := by
  simp only [image_value,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single_of_mem (moved g x) (mem_univ _)]
  · simp only [part,and_true, mul_ite, mul_zero,ite_and]
  · intro w _ ne
    simp [Ne.symm ne]

theorem blind_of_zero (f : (Fin d → Words I q) → ℤ)
    (hz : ∀ w : Fin d → SiteMatrices I J q, Sparse w r k →
      ∑ z, f z * value (contract u) w z = 0)
    (x : Fin d → Words I q) : Blind u q r k (fun σ => f (act σ x)) := by
  intro C _ c hc b y
  have z := extract (part f u x y c b) (fun S => by
    rw [← polar_sum]
    exact hz _ (sparse_comp _ hc))
  refine Eq.trans (sum_congr rfl (fun σ _ => ?_)) z
  rw [part,row_eq]
  exact if_congr (key_eq c σ b) rfl rfl

end
end Eto.PermTest
#print axioms Eto.PermTest.blind_of_zero
