import OrbitCriterion

/-! # From orbit cost to a short list with a controlled number of exceptions -/
namespace Eto.Trains

/-- The orbit of a very cheap word cannot require many distinct letters
even after discarding a positive fraction of its positions. -/
theorem few_budget {q d R : ℕ} (hr : 0 < R) :
    2^(q/(R*R)*d) < (2^(q/R)+1)^(d/R+1) := by
  have e : q/(R*R)*d ≤ q/R*(d/R+1) := by
    rw [← Nat.div_div_eq_div_mul]
    calc
      _ ≤ q/R/R*((d/R+1)*R) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ d hr |>.le.trans_eq
            (Nat.mul_comm _ _))
      _ = (q/R/R*R)*(d/R+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have less := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [pow_mul 2 (q/R)] at less
  exact less.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _))

/-- To pay the cost of every reordering, allocate part of the rate to
recording the exceptional positions and their individual labels. -/
theorem many_budget {b q r d : ℕ} (hr : 0 < r) (hq : (b+2)*2*r ≤ q)
    (size : d ≤ 2^(b*q)) :
    2^d * (2^(q/((b+2)*2*r)))^d * d^(d/((b+2)*2*r)) ≤ 2^(q/r*d) := by
  let s := (b+2)*2*r
  have hs : 0 < s := by unfold s; positivity
  have one : s*d ≤ q*d := Nat.mul_le_mul_right d hq
  have a : s*(q/s*d) ≤ q*d := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right d (Nat.mul_div_le _ _)
  have c : s*(b*q*(d/s)) ≤ b*(q*d) := by
    rw [show s*(b*q*(d/s)) = b*(q*(s*(d/s))) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  have hrq : r ≤ q := (Nat.le_mul_of_pos_left r (by positivity : 0 < (b+2)*2)).trans hq
  have hi : q ≤ 2*r*(q/r) := by
    have h1 := Nat.lt_mul_div_succ q hr
    have h2 := Nat.le_mul_of_pos_right r (Nat.div_pos hrq hr)
    rw [mul_assoc]
    rw [mul_add,mul_one] at h1
    omega
  have bd : d+(q/s)*d+b*q*(d/s) ≤ (q/r)*d := by
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add s,mul_add s]
    calc
      _ ≤ q*d + q*d + b*(q*d) := Nat.add_le_add (Nat.add_le_add one a) c
      _ = (b+2)*(q*d) := by ring
      _ ≤ (b+2)*(2*r*(q/r)*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d hi)
      _ = _ := by unfold s; ring
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size (d/s))).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) bd

end Eto.Trains

#print axioms Eto.Trains.many_budget
