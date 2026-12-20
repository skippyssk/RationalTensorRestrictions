import SparseTest

/-! Push integer tests from permutation choices to words without
increasing their bit bound by more than the log of the number of choices. -/

namespace Eto.PermTest

open Eto.Trains Finset
open scoped Classical

variable {G X : Type} [Fintype G] {d : ℕ}

noncomputable def push (w : G → Fin d → X) (g : G → ℤ) (x : Fin d → X) : ℤ :=
  ∑ σ, if w σ = x then g σ else 0

theorem push_dot [Fintype X] (w : G → Fin d → X) (g : G → ℤ) (z : (Fin d → X) → ℤ) :
    ∑ x, push w g x * z x = ∑ σ, g σ * z (w σ) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem push_bound (w : G → Fin d → X) (g : G → ℤ) {l b : ℕ}
    (hg : ∀ σ, |g σ| ≤ 2^l) (sz : Fintype.card G ≤ 2^b) :
    ∀ x, |push w g x| ≤ 2^(l+b) := by
  intro x
  have h (σ : G) : |if w σ = x then g σ else 0| ≤ (2:ℤ)^l := by
    split
    · exact hg σ
    · rw [abs_zero]
      positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun σ _ => h σ)).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast sz) (by positivity)

theorem perm_card {P : Type} [Fintype P] [DecidableEq P] {d q k : ℕ} (h : d ≤ 2^(k*q)) :
    Fintype.card (P → Equiv.Perm (Fin d)) ≤ 2^((k*Fintype.card P)*q*d) := by
  have perm : Fintype.card (Equiv.Perm (Fin d)) ≤ Fintype.card (Fin d → Fin d) :=
    Fintype.card_le_of_injective (fun σ : Equiv.Perm (Fin d) => (σ : Fin d → Fin d))
      (fun _ _ e => Equiv.ext (congrFun e))
  rw [Fintype.card_fun, Fintype.card_fin] at perm
  rw [Fintype.card_fun]
  refine (Nat.pow_le_pow_left (perm.trans (Nat.pow_le_pow_left h d)) _).trans ?_
  rw [← pow_mul, ← pow_mul, show k*q*(d*Fintype.card P) = k*Fintype.card P*q*d by ring]

end Eto.PermTest

#print axioms Eto.PermTest.push_dot
#print axioms Eto.PermTest.push_bound
#print axioms Eto.PermTest.perm_card
