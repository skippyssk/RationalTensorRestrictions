import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Copy overhead for a cycle

The block length is chosen once for a given positive rate. Each full
block reserves r base-q digits, enough to pay for one factor r. We
charge the last incomplete block at the full block length. Its cost
is therefore constant in n.
-/

namespace Eto.RingNet
open Filter

private theorem linear_budget {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((d*n : ℕ) : ℝ) ≤ Real.exp (δ*n) := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_exp_iff.mpr hδ)).const_mul (d : ℝ)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  change (d:ℝ) * ((n:ℝ)^1 / Real.exp δ ^ n) < 1 at hn
  rw [pow_one, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul,
    ← Real.exp_nat_mul, mul_comm (n:ℝ) δ] at hn
  simpa only [Nat.cast_mul] using hn.le

theorem budget (r q : ℕ) (hr : 0 < r) (hq : 2 ≤ q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ h b t : ℕ, 0 < b ∧ (r*b)^h ≤ q^n ∧
      (q^2)^n ≤ t * (b^h * b^h) ∧
      ((t * (h*b^2+1) : ℕ) : ℝ) ≤ Real.exp (ε*n) := by
  have hq' : 0 < q := by omega
  have half := half_pos he
  let c := q^(2*r)
  obtain ⟨m,hm⟩ := exists_nat_gt ((c:ℝ) / (ε/2))
  let ℓ := m+r
  let b := q^m
  let tail := q^(2*ℓ)
  have hℓ : 0 < ℓ := Nat.add_pos_right _ hr
  have small : (c : ℝ) ≤ Real.exp (ε/2*ℓ) := by
    calc
      _ ≤ (m:ℝ) * (ε/2) := ((div_lt_iff₀ half).mp hm).le
      _ ≤ ε/2*ℓ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right m r) half.le
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  filter_upwards [linear_budget half (tail * (b^2+1)),eventually_ge_atTop 1] with n lin hn
  let h := n/ℓ
  have fit : ℓ*h ≤ n := Nat.mul_div_le n ℓ
  have left : n ≤ ℓ*h + ℓ := by
    have a := Nat.mod_add_div n ℓ
    have bnd := Nat.mod_lt n hℓ
    unfold h
    omega
  have hle : h ≤ n := Nat.div_le_self _ _
  refine ⟨h,b,c^h * tail,by unfold b; positivity,?_,?_,?_⟩
  · have cap : r*b ≤ q^ℓ := by
      rw [show ℓ = m+r from rfl,pow_add,mul_comm r]
      exact Nat.mul_le_mul_left b
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq r))
    apply (Nat.pow_le_pow_left cap h).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq' fit
  · unfold c tail b
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right hq'
    calc
      2*n ≤ 2*(ℓ*h+ℓ) := Nat.mul_le_mul_left 2 left
      _ = _ := by unfold ℓ; ring
  · have major : tail * (h*b^2+1) ≤ tail * (b^2+1) * n := by
      rw [mul_assoc,add_mul,one_mul,mul_comm h]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hle) hn)
    have first : ((c^h : ℕ) : ℝ) ≤ Real.exp (ε/2*n) := by
      rw [Nat.cast_pow]
      refine (pow_le_pow_left₀ (by positivity) small h).trans ?_
      rw [← Real.exp_nat_mul, mul_comm (h:ℝ), mul_assoc]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast fit) half.le)
    rw [mul_assoc,Nat.cast_mul]
    calc
      _ ≤ Real.exp (ε/2*n) * Real.exp (ε/2*n) :=
        mul_le_mul first ((Nat.cast_le.mpr major).trans lin) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add, ← add_mul, add_halves]

end Eto.RingNet

#print axioms Eto.RingNet.budget
