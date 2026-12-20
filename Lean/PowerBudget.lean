import IntegralPower
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform estimates for the power argument
-/

namespace Eto
open Filter
open OAI.NumberTheory.RankCircuits.Modular

/-- A bit count for the subset-sum estimate at one site. -/
theorem count_bits (a d H n : ℕ) :
    2 * d^n * (a^n * 2^(H*n)) + 1 ≤ 2^((d+a+H)*n + 2) := by
  have h : d^n * (a^n * 2^(H*n)) ≤ 2^((d+a+H)*n) := by
    rw [add_mul,add_mul,pow_add,pow_add,mul_assoc,pow_mul 2 d,pow_mul 2 a]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have : 0 < 2^((d+a+H)*n) := by positivity
  rw [mul_assoc,pow_add]
  omega

/-- A fixed polynomial factor consumes at most half of the exponential
budget once the power is sufficiently large. -/
theorem power_budget {ε : ℝ} (he : 0 < ε) (d a H s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ Real.exp ((ε/2)*n) →
      ((m * (n+1)^s * ((d+a+H)*n + 2) : ℕ) : ℝ) ≤ Real.exp (ε*n) := by
  let b := d+a+H+2
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (s+1)
    (Real.one_lt_exp_iff.mpr (show 0 < ε/2 by positivity))).const_mul ((b:ℝ)^(s+1))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with n hn hn1 m hm
  change (b:ℝ)^(s+1) * ((n:ℝ)^(s+1) / Real.exp (ε/2)^n) < 1 at hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow,
    ← Real.exp_nat_mul,mul_comm (n:ℝ) (ε/2)] at hn
  have linear : (d+a+H)*n + 2 ≤ b*n := by
    unfold b
    rw [add_mul (d+a+H) 2]
    omega
  have plus : n+1 ≤ b*n := by
    unfold b
    rw [add_mul]
    omega
  have cost : (n+1)^s * ((d+a+H)*n + 2) ≤ (b*n)^(s+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left plus _) linear
  rw [mul_assoc,Nat.cast_mul]
  calc
    _ ≤ Real.exp (ε/2*n) * Real.exp (ε/2*n) :=
      mul_le_mul hm (le_trans (by exact_mod_cast cost) hn.le)
        (by positivity) (by positivity)
    _ = Real.exp (ε*n) := by rw [← Real.exp_add,← add_mul,add_halves]

/-- One precision rate works for all positive powers. The word index
has one coordinate for every site, each a word of length n. -/
theorem power_precision {P : Type} [Fintype P] [DecidableEq P]
    {I : P → Type} [∀ p,Fintype (I p)] (t : (∀ p,I p) → ℤ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ a k : ℕ,
      Fintype.card (∀ p, Fin n → I p) ≤ 2^a ∧
      (∀ x : ∀ p, Fin n → I p, |∏ i : Fin n, t (fun p => x p i)| ≤ (2:ℤ)^k) ∧
      a+k < c*n := by
  obtain ⟨h,ht⟩ := bound_exists (fun x => (t x : ℚ))
  have b (x) : |t x| ≤ (2:ℤ)^h := by exact_mod_cast ht x
  let d := Fintype.card (∀ p,I p)
  refine ⟨d+h+1,Nat.succ_pos _,fun n hn => ⟨d*n,h*n,?_,?_,?_⟩⟩
  · rw [Fintype.card_congr (Equiv.piComm (fun p (_ : Fin n) => I p))]
    exact card_words _ _
  · intro x
    rw [Finset.abs_prod,pow_mul]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |t (fun p => x p i)|)
        (g := fun _ => (2:ℤ)^h) (fun _ _ => abs_nonneg _) (fun i _ => b _)
  · rw [← add_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn

end Eto

#print axioms Eto.count_bits
#print axioms Eto.power_budget
#print axioms Eto.power_precision
