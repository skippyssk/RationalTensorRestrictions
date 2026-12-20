import Transport

namespace Eto.PermTest
open Filter

-- The remainder uses at most d labels. Its cost is included in 8^d.
theorem window_rate (m t : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ r N : ℕ, 0 < r ∧ 0 < N ∧ ∀ q d b : ℕ, N ≤ q → 0 < d → b < q → m^q ≤ d →
    (((4^d * 2^(q/r*d) * ((m+2)*q*d+1)^t * m^b : ℕ) : ℝ) ≤
      Real.exp (ε*((d*q+b : ℕ) : ℝ))) := by
  have hp : 0 < ε/2 := half_pos he
  obtain ⟨r,hr⟩ := exists_nat_gt (2/(ε/2))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Tensor.Forward.poly_le hp (m+2) t)
  have rp : (0:ℝ) < r := lt_trans (by positivity) hr
  have rp' : 0 < r := by exact_mod_cast rp
  refine ⟨r, N+3*r, rp', by positivity, fun q d b hq hd hb hmq => ?_⟩
  have tail : m^b ≤ d := by
    by_cases hm : m = 0
    · subst m
      cases b <;> simp
      exact hd
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hb.le).trans hmq
  have first : (3:ℝ)+((q/r : ℕ) : ℝ) ≤ ε/2*q := by
    have a : (3:ℝ)*r ≤ q := by exact_mod_cast (show 3*r ≤ q by omega)
    have b : ((q/r : ℕ) : ℝ)*r ≤ q := by exact_mod_cast Nat.div_mul_le_self q r
    rw [← mul_le_mul_iff_left₀ rp,add_mul,mul_right_comm (ε/2),mul_comm (ε/2)]
    have c : (2:ℝ) ≤ (r:ℝ)*(ε/2) := ((div_lt_iff₀ hp).mp hr).le
    exact (add_le_add a b).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right c (by positivity)))
  have pow : ((8^d * 2^(q/r*d) : ℕ) : ℝ) ≤ Real.exp (ε/2*((d*q : ℕ):ℝ)) := by
    rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,← add_mul,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    have two : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    refine (pow_le_pow_left₀ (by norm_num) two _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right first (Nat.cast_nonneg d)).trans_eq (by ring)
  have main : 4^d * 2^(q/r*d) * ((m+2)*q*d+1)^t * m^b ≤
      8^d * 2^(q/r*d) * ((m+2)*(d*q)+1)^t := by
    refine (Nat.mul_le_mul_left _ (tail.trans Nat.lt_two_pow_self.le)).trans_eq ?_
    rw [show (8:ℕ) = 4*2 by decide,mul_pow]
    ring
  have hdq : N ≤ d*q := (show N ≤ q by omega).trans (Nat.le_mul_of_pos_left _ hd)
  refine (Nat.cast_le (α := ℝ)).mpr main |>.trans ?_
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul pow (hN _ hdq) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← add_mul,add_halves]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_add_right _ _)) he.le)

end Eto.PermTest

#print axioms Eto.PermTest.window_rate
