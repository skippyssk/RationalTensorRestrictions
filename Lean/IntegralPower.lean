import Concrete

/-!
# Clearing dyadic denominators on every site

Multiplying each local matrix by the same power of two produces integral
matrices with at most twice the original bit bound. A common rational
coefficient cancels these powers without changing the two
errors or increasing the number of summands.
-/

open Filter
namespace Eto
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

private theorem clear_entry {k : ℕ} {x : ℝ} (h : Height k x) :
    ∃ z : ℤ, |z| ≤ (2:ℤ)^(k+k) ∧ (z : ℝ) = 2^k * x := by
  obtain ⟨bound,d,hd,t,ht⟩ := h
  let z : ℤ := 2^(k-d) * t
  have hz : (z : ℝ) = 2^k * x := by
    simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← ht,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel hd]
  have le : |(z : ℝ)| ≤ 2^(k+k) := by
    rw [hz,abs_mul,abs_of_pos (show 0 < (2:ℝ)^k by positivity),pow_add]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  exact ⟨z,by exact_mod_cast le,hz⟩

private theorem exp_budget {t : ℝ} (ht : 0 ≤ t) : (2:ℝ)^t ≤ Real.exp t := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  apply mul_le_of_le_one_left ht
  exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (J p)]

/-- Uniform control of integral entries, with the requested error rate
and the requested exponential budget on the number of terms. -/
theorem integral_power_common {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (c : ℕ) (hc : 0 < c) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (W : Type) (_ : Fintype W)
      (α : ℚ) (N : W → SiteMatrices I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      Fintype.card W ≤ 2^n ∧
      (∀ j p x y, |N j p x y| ≤ (2:ℤ)^(H*n)) ∧
      ∀ x : Words I n, Error (c*n) (((tpow t n x : ℤ) : ℚ) -
        ∑ j, α * ∑ y : Words J n, ((tpow u n y : ℤ) : ℚ) *
          ∏ p, (N j p (fun i => x i p) (fun i => y i p) : ℚ)) := by
  obtain ⟨H,large⟩ := h (min ε 1) (lt_min he zero_lt_one) c hc
  refine ⟨H+H,?_⟩
  filter_upwards [large] with n hn
  obtain ⟨W,fin,M,z,count,height,err⟩ := hn
  choose N bound val using fun j p x y => clear_entry (height j p x y)
  let α : ℚ := ((2^(H*n))^Fintype.card P)⁻¹
  refine ⟨W,fin,α,N,?_,?_,?_,?_⟩
  · refine count.trans ((exp_budget (by positivity)).trans ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · have p : min ε 1 * n ≤ n := mul_le_of_le_one_left (by positivity) (min_le_right _ _)
    have r : (Fintype.card W : ℝ) ≤ 2^n := by
      rw [← Real.rpow_natCast]
      exact count.trans (Real.rpow_le_rpow_of_exponent_le one_le_two p)
    exact_mod_cast r
  · rw [add_mul]
    exact bound
  · intro x
    have term_eq (j : W) : (α : ℝ) *
        (∑ y : Words J n, (∏ i, (u (y i) : ℝ)) *
          ∏ p, (N j p (fun i => x i p) (fun i => y i p) : ℝ)) =
        ∑ y : Words J n, (∏ p, M j p (fun i => x i p) (fun i => y i p)) *
          ∏ i, (u (y i) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [val, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      unfold α
      push_cast
      rw [mul_left_comm,inv_mul_cancel_left₀ (by positivity),mul_comm]
    refine ⟨z x,?_⟩
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [tpow_apply]
    push_cast
    simp_rw [term_eq]
    simpa only [Rat.cast_intCast] using err x

/-- Uniform control of integral entries, with the requested error rate
and the requested exponential budget on the number of terms. -/
theorem integral_power {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (c : ℕ) (hc : 0 < c) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (W : Type) (_ : Fintype W)
      (α : W → ℚ) (N : W → SiteMatrices I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (∀ j p x y, |N j p x y| ≤ (2:ℤ)^(H*n)) ∧
      ∀ x : Words I n, Error (c*n) (((tpow t n x : ℤ) : ℚ) -
        ∑ j, α j * ∑ y : Words J n, ((tpow u n y : ℤ) : ℚ) *
          ∏ p, (N j p (fun i => x i p) (fun i => y i p) : ℚ)) := by
  obtain ⟨H,ev⟩ := integral_power_common h c hc ε he
  refine ⟨H,?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨W,fin,α,N,count,_,bound,err⟩ := hn
  exact ⟨W,fin,fun _ => α,N,count,bound,err⟩

end Eto

#print axioms Eto.integral_power_common
#print axioms Eto.integral_power
