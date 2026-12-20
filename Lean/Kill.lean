import Detection
import GlobalTest

/-!
# Transport of product tests

A vanishing local factor can depend on both the summand and the input
tuple. The contractions over complex scalars are bilinear, with no
conjugation. Only the product of the integer tests is used in detection.
-/

namespace Eto
open OAI.NumberTheory.RankCircuits.Modular

variable {P W : Type} [Fintype P] [DecidableEq P] [Fintype W]
    {D A : P → Type} [∀ p, Fintype (D p)] [∀ p, Fintype (A p)]

/-- Interchanging the finite sums factors a product test into local pairings. -/
theorem transport_test (F : (∀ p,D p) → ℂ) (y : W → (∀ p,A p) → ℂ)
    (M : W → ∀ p, A p → D p → ℂ)
    (rep : ∀ x, F x = ∑ j, ∑ a, y j a * ∏ p, M j p (a p) (x p))
    (v : ∀ p, D p → ℂ) :
    ∑ x, (∏ p, v p (x p)) * F x =
      ∑ j, ∑ a, y j a * ∏ p, ∑ d, v p d * M j p (a p) d := by
  simp only [rep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.prod_mul_distrib, mul_left_comm]

/-- When each supported input has some vanishing factor, the whole
rational approximation is annihilated by the product of the tests. -/
theorem kill_rational (F : (∀ p,D p) → ℚ) (y : W → (∀ p,A p) → ℂ)
    (M : W → ∀ p, A p → D p → ℂ)
    (rep : ∀ x, (F x : ℂ) = ∑ j, ∑ a, y j a * ∏ p, M j p (a p) (x p))
    (v : ∀ p, D p → ℤ)
    (hit : ∀ j a, y j a ≠ 0 → ∃ p, ∑ x, (v p x : ℂ) * M j p (a p) x = 0) :
    ∑ x, (∏ p, (v p (x p) : ℚ)) * F x = 0 := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [transport_test (fun x => (F x : ℂ)) y M rep (fun p x => v p x)]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
  by_cases h : y j a = 0
  · rw [h,zero_mul]
  obtain ⟨p,hp⟩ := hit j a h
  rw [Finset.prod_eq_zero (Finset.mem_univ p) hp,mul_zero]

/-- The same signed product test annihilates the integer demand once
the precision exceeds the size and coefficient bit bounds. -/
theorem kill {a k b : ℕ} (z : (∀ p,D p) → ℤ) (F : (∀ p,D p) → ℚ)
    (size : Fintype.card (∀ p,D p) ≤ 2^a) (bound : ∀ x, |z x| ≤ (2:ℤ)^k)
    (bits : a+k < b) (err : ∀ x, Error b ((z x : ℚ) - F x))
    (y : W → (∀ p,A p) → ℂ) (M : W → ∀ p, A p → D p → ℂ)
    (rep : ∀ x, (F x : ℂ) = ∑ j, ∑ a, y j a * ∏ p, M j p (a p) (x p))
    (v : ∀ p, D p → ℤ) (hv : ∀ p x, |v p x| ≤ 1)
    (hit : ∀ j a, y j a ≠ 0 → ∃ p, ∑ x, (v p x : ℂ) * M j p (a p) x = 0) :
    ∑ x, (∏ p, v p (x p)) * z x = 0 := by
  refine signed_detection z F size bound bits err (fun x => ∏ p, v p (x p)) ?_ ?_
  · intro x
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun p _ => hv p (x p))).trans (by simp)
  · simpa only [Int.cast_prod] using kill_rational F y M rep v hit

end Eto

#print axioms Eto.transport_test
#print axioms Eto.kill_rational
#print axioms Eto.kill
