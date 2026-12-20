import SmallTests
import RankTransfer
import StackRank

/-! A bounded integer linear matrix test on an arbitrary train. -/

namespace Eto.Trains
open OAI.NumberTheory.EllipticRank.Star.Pump
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Eto.Rebuild

variable {B D X W : Type} [Fintype D] [Fintype B] [Fintype X]

/-- Integer-valued matrix before taking its rational rank. -/
def run (A : B → D → X → ℤ) (z : X → ℤ) (b : B) (j : D) : ℤ :=
  ∑ x, A b j x * z x

/-- Rational matrix associated to an integer-valued test. -/
def out (A : B → D → X → ℤ) (z : X → ℤ) : Matrix B D ℚ :=
  Matrix.of fun b j => (run A z b j : ℚ)

omit [Fintype D] [Fintype B] in
theorem dot_bound {a k : ℕ} (f g : X → ℤ) (hc : Fintype.card X ≤ 2^a)
    (hf : ∀ x, |f x * g x| ≤ 2^k) : |∑ x, f x * g x| ≤ 2^(a+k) := by
  have each (x : X) : |((f x * g x : ℤ) : ℚ)| ≤ 2^k := by exact_mod_cast hf x
  have bd := abs_sum_bound (fun x _ => each x) (by positivity)
    (show Finset.univ.card (α := X) ≤ 2^a by simpa using hc)
  rw [← Int.cast_sum, ← pow_add] at bd
  exact_mod_cast bd

omit [Fintype B] in
private theorem test_kill {a h l k c : ℕ} [Fintype W] (A : B → D → X → ℤ)
    (v : X → ℤ) (z : W → X → ℤ) (α : W → ℚ)
    (size : Fintype.card X ≤ 2^a)
    (height : ∀ x, |v x| ≤ 2^k)
    (width : Fintype.card D ≤ 2^h)
    (coeff : ∀ b j x, |A b j x| ≤ 2^l)
    (prec : a + k + (h+l) < c)
    (err : ∀ x, Error c ((v x : ℚ) - ∑ w, α w * z w x))
    (e : D → ℤ) (he : ∀ j, |e j| ≤ 1)
    (kill : ∀ p : W × B, ∑ j, e j * run A (z p.1) p.2 j = 0)
    (b : B) : ∑ j, (e j : ℚ) * (run A v b j : ℚ) = 0 := by
  let f x := ∑ j, e j * A b j x
  have bound (x : X) : |f x| ≤ 2^(h+l) := by
    apply dot_bound e (fun j => A b j x) width
    intro j
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he j)).trans (coeff b j x)
  have swap (y : X → ℤ) : ∑ x, f x * y x = ∑ j, e j * run A y b j := by
    simp only [f, run, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have kills : (∑ x, (f x : ℚ) * ∑ w, α w * z w x) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro w _
    have g : ∑ x, (f x : ℚ) * z w x = 0 := by exact_mod_cast (swap (z w)).trans (kill (w,b))
    simp_rw [mul_left_comm _ (α w), ← Finset.mul_sum, g, mul_zero]
  have result := short_detection v _ size height prec err f bound kills
  rw [swap] at result
  exact_mod_cast result

/-- Charge the signed-test dimension to the number of words and the
maximum test rank on an individual word. The scalar heights are free. -/
theorem finite_estimate {a h l k c H R : ℕ} [Fintype W] (A : B → D → X → ℤ)
    (v : X → ℤ) (z : W → X → ℤ) (α : W → ℚ)
    (size : Fintype.card X ≤ 2^a)
    (height : ∀ x, |v x| ≤ 2^k)
    (width : Fintype.card D ≤ 2^h)
    (coeff : ∀ b j x, |A b j x| ≤ 2^l)
    (prec : a + k + (h+l) < c)
    (err : ∀ x, Error c ((v x : ℚ) - ∑ w, α w * z w x))
    (small : ∀ w x, |z w x| ≤ 2^H)
    (rank : ∀ w, (out A (z w)).rank ≤ R) :
    (out A v).rank ≤ (h+(a+(l+H))+2) * (Fintype.card W * R) := by
  let Z (p : W × B) := run A (z p.1) p.2
  have bound (p : W × B) (j : D) : |Z p j| ≤ ((2^(a+(l+H)) : ℕ) : ℤ) := by
    push_cast
    apply dot_bound _ _ size
    intro x
    rw [abs_mul, pow_add]
    exact mul_le_mul (coeff p.2 j x) (small p.1 x) (abs_nonneg _) (by positivity)
  refine (rankTransfer Z (out A v) bound (bits_usable width)
    (test_kill A v z α size height width coeff prec err)).trans ?_
  apply Nat.mul_le_mul_left
  apply (stackRank (fun p j => (Z p j : ℚ))).trans
  simpa only [Finset.card_univ,Nat.nsmul_eq_mul,out,Z] using
    Finset.sum_le_card_nsmul Finset.univ (fun w => (out A (z w)).rank) R (fun w _ => rank w)

end Eto.Trains

#print axioms Eto.Trains.finite_estimate
