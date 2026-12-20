import NearCarry

/-! Integer tests and a Hamming truncation. Only the integral points and the
error are bounded. No estimate on a factorization or a decoding map is used. -/
namespace Eto.Lift
open Finset
noncomputable section
variable {G : Type} {d k l m b c : ℕ}

def mix (v : G → Fin d → ℤ) (y : G → Fin d → ℝ) (S : Finset (Fin d)) (s : G) : ℝ :=
  ∏ i, if i ∈ S then (v s i : ℝ) - y s i else y s i

theorem expand (v : G → Fin d → ℤ) (y : G → Fin d → ℝ) (s : G) :
    (∏ i, (v s i : ℝ)) = ∑ S ∈ (univ : Finset (Fin d)).powerset, mix v y S s := by
  have eq := prod_add (fun i => (v s i : ℝ) - y s i) (y s) univ
  simp only [sub_add_cancel] at eq
  rw [eq]
  refine sum_congr rfl fun S _ => ?_
  unfold mix
  rw [prod_ite]
  congr 2 <;> ext i <;> simp

theorem large_bound (v : G → Fin d → ℤ) (y : G → Fin d → ℝ)
    (hv : ∀ s i, |v s i| ≤ 2^k) (he : ∀ s i, |(v s i : ℝ) - y s i| ≤ ((2:ℝ)^l)⁻¹)
    (s : G) (S : Finset (Fin d)) (hs : m < S.card) :
    |mix v y S s| ≤ 2^((k+1)*d) / 2^(l*(m+1)) := by
  have hy (i : Fin d) : |y s i| ≤ 2^(k+1) := by
    have hv' : |(v s i : ℝ)| ≤ 2^k := by exact_mod_cast hv s i
    have h1 := (he s i).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have h2 := abs_sub_le (y s i) (v s i) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at h2
    rw [pow_succ]
    linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)]
  unfold mix
  rw [prod_ite,abs_mul,abs_prod,abs_prod,div_eq_mul_inv,mul_comm (2^((k+1)*d):ℝ)]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => he s i)).trans
    rw [prod_const,inv_pow,← pow_mul]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    apply Nat.mul_le_mul_left
    simpa using hs
  · apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hy i)).trans
    rw [prod_const,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    apply Nat.mul_le_mul_left
    exact (card_filter_le _ _).trans (by simp)

set_option maxHeartbeats 600000 in
theorem truncate [Fintype G] (g : G → ℤ) (v : G → Fin d → ℤ) (y : G → Fin d → ℝ)
    (hv : ∀ s i, |v s i| ≤ 2^k) (he : ∀ s i, |(v s i : ℝ) - y s i| ≤ ((2:ℝ)^l)⁻¹)
    (hb : Fintype.card G ≤ 2^b) (hc : ∀ s, |g s| ≤ 2^c)
    (gap : d + b + c + (k+1)*d < l*(m+1))
    (kill : ∀ S : Finset (Fin d), S.card ≤ m → (∑ s, (g s : ℝ) * mix v y S s) = 0) :
    (∑ s, g s * ∏ i, v s i) = 0 := by
  let Z := (2:ℝ)^c * (2^((k+1)*d) / 2^(l*(m+1)))
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have bound (S : Finset (Fin d)) : |∑ s, (g s : ℝ) * mix v y S s| ≤ 2^b * Z := by
    by_cases hs : S.card ≤ m
    · rw [kill S hs,abs_zero]
      positivity
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : G, Z := sum_le_sum fun s _ => by
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast hc s : |(g s : ℝ)| ≤ 2^c)
          (large_bound v y hv he s S (lt_of_not_ge hs)) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hZ
  have small : |((∑ s, g s * ∏ i, v s i : ℤ) : ℝ)| < 1 := by
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,expand v y,mul_sum]
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans_lt
    apply (sum_le_sum (fun S _ => bound S)).trans_lt
    rw [sum_const,nsmul_eq_mul,card_powerset,card_univ,Fintype.card_fin]
    unfold Z
    push_cast
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← pow_add,← pow_add,← pow_add,
      div_lt_iff₀ (by positivity),one_mul]
    apply pow_lt_pow_right₀ (by norm_num)
    omega
  have int_lt : |∑ s, g s * ∏ i, v s i| < 1 := by exact_mod_cast small
  rw [abs_lt] at int_lt
  omega

end
end Eto.Lift
