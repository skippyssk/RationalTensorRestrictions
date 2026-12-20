import Detection
import PowerBudget

/-!
# Signed kernel tests on a diagonal demand
-/

namespace Eto
open Filter
open OAI.NumberTheory.RankCircuits.Modular

/-- The diagonal test separates signed left-kernel vectors, column by
column. No bound on the scalar or the matrix entries is required. -/
theorem diag_test {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    (hn : 0 < n) (G : (Fin n → D) → (Fin n → D) → ℤ) (α : ℚ)
    (err : ∀ x y, Error ((Fintype.card D + 1)*n)
      (((if x = y then 1 else 0 : ℤ) : ℚ) - α * (G x y : ℚ)))
    (v : (Fin n → D) → ℤ) (hv : ∀ x, |v x| ≤ 1)
    (kills : ∀ y, ∑ x, G x y * v x = 0) : v = 0 := by
  funext y
  have bits : Fintype.card D*n + 0 < (Fintype.card D + 1)*n := by
    rw [add_mul,one_mul]
    omega
  have bound (x : Fin n → D) : |(if x = y then 1 else 0 : ℤ)| ≤ 2^0 := by
    split <;> simp
  have kill : ∑ x, (v x : ℚ) * (α * G x y) = 0 := by
    calc
      _ = α * ((∑ x, G x y * v x : ℤ) : ℚ) := by
        rw [Int.cast_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Int.cast_mul,mul_left_comm,mul_comm (v x : ℚ)]
      _ = 0 := by rw [kills,Int.cast_zero,mul_zero]
  have det := signed_detection (fun x => if x = y then 1 else 0)
    (fun x => α * G x y) (card_words D n) bound bits (fun x => err x y) v hv kill
  simpa [mul_ite] using det

/-- The linear loss in the diagonal estimate fits in the remaining
half of the exponential budget for all sufficiently large powers. -/
theorem diag_budget (D : Type) [Fintype D] {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ Real.exp ((ε/2)*n) →
      ((((Fintype.card D + H)*n + 2) * m : ℕ) : ℝ) ≤ Real.exp (ε*n) := by
  filter_upwards [power_budget he (Fintype.card D) 0 H 0] with n hn m hm
  rw [Nat.mul_comm _ m]
  simpa only [pow_zero, mul_one, add_zero] using hn m hm

end Eto

#print axioms Eto.diag_test
#print axioms Eto.diag_budget
