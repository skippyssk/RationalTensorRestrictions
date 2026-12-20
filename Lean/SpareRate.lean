import BallBase

/-! # Exponential length suffices for the permutation lift -/

namespace Eto.PermTest
open Finset
open scoped Classical

private theorem room {c n : ℕ} (hn : 0 < n) :
    (2^(2*((2*c+3)*n))+1)^(2^(2*c*n)) < (2:ℕ)^(2^(2*((2*c+3)*n))) := by
  let l := (2*c+3)*n
  have h : 3 ≤ l := le_trans (show 3 ≤ 2*c+3 by omega)
    (Nat.le_mul_of_pos_right _ hn)
  have hl : 2*l+1 ≤ 2^l := by
    have step (k : ℕ) : 2*(k+3)+1 ≤ 2^(k+3) := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.succ_add,pow_succ]
        omega
    simpa only [Nat.sub_add_cancel h] using step (l-3)
  have e : 2*c*n < l := Nat.mul_lt_mul_of_pos_right (by omega) hn
  have b : (2*l+1)*2^(2*c*n) < 2^(2*l) := by
    conv_rhs => rw [two_mul l,pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt hl (Nat.pow_lt_pow_right (by decide) e) (by positivity)
  refine lt_of_le_of_lt (Nat.pow_le_pow_left
    (show 2^(2*l)+1 ≤ (2:ℕ)^(2*l+1) by
      rw [pow_succ]
      have : 0 < (2:ℕ)^(2*l) := by positivity
      omega) _) ?_
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) b

private theorem seats {a c n : ℕ} (hn : 0 < n) :
    (2*(2^(a*n)*2^(2*((2*c+3)*n)))+1)*2^(2*((2*c+3)*n)) ≤
      (2:ℕ)^((a+4*(2*c+3)+2)*n) := by
  let z := 2^(a*n)*2^(2*((2*c+3)*n))
  have h : 2*z+1 ≤ 2^2*z := by
    have hz : 0 < z := by unfold z; positivity
    omega
  refine (Nat.mul_le_mul_right _ h).trans ?_
  unfold z
  rw [← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [hn]

/-- The auxiliary length for storing the weights can have any sufficiently
large fixed exponential rate. -/
def liftCost (a c : ℕ) := 2*(a+4*(2*c+3)+2)

theorem spare_capacity {a c b q x : ℕ} (hq : 0 < q) (hb : 2^(liftCost a c*q) ≤ b)
    (hx : x ≤ 2^(2*c*(q*(b+b)))) :
    ∃ M : ℕ, (2*(2^(a*q*(b+b))*M)+1)*M ≤ Nat.factorial (b+b) ∧
      (M+1)^x < 2^M := by
  let n := q*(b+b)
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hn : 0 < n := by unfold n; positivity
  refine ⟨2^(2*((2*c+3)*n)), ?_, ?_⟩
  · rw [Nat.mul_assoc a]
    refine (seats hn).trans ?_
    have he : (a+4*(2*c+3)+2)*n = (liftCost a c*q)*b := by
      unfold liftCost n
      ring
    rw [he,pow_mul 2,← Nat.factorial_mul_ascFactorial]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hb) b).trans
      ((Nat.pow_succ_le_ascFactorial _ _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by positivity) hx) (room hn)

end Eto.PermTest

#print axioms Eto.PermTest.spare_capacity
