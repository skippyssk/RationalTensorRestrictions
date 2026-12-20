import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A counting gap for bounded gate certificates

All estimates are in the natural numbers. A group of k positions contributes
at least a factor of two when increasing the alphabet from k to k+1.
-/

open Filter
namespace Eto.Hidden

private theorem linear_term (k m : ℕ) :
    k^m * (k + m) ≤ (k+1)^m * k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = k^m * (k * (k + (m+1))) := by ring
      _ ≤ k^m * ((k + m) * (k+1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (k^m * (k + m)) * (k+1) := by ring
      _ ≤ ((k+1)^m * k) * (k+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem doubling (k : ℕ) (hk : 0 < k) : 2 * k^k ≤ (k+1)^k := by
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ = k^k * (k+k) := by ring
    _ ≤ _ := linear_term k k

private theorem gain (k s q : ℕ) (hk : 0 < k) (hs : q*k ≤ s) :
    2^q * k^s ≤ (k+1)^s := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hs
  rw [ht, pow_add k, pow_add (k+1), ← mul_assoc, mul_comm q k, pow_mul, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (doubling k hk) _)
    (Nat.pow_le_pow_left (Nat.le_succ k) _)

private theorem room (m : ℕ) (hm : 8 ≤ m) : 8 * (2*m + 1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

private theorem scale (n : ℕ) (hn : 16 ≤ n) : 8 * n * 2^(n/2) ≤ 2^n := by
  calc
    _ ≤ 2^(n/2) * 2^(n/2) := by
      apply Nat.mul_le_mul_right
      have h := room (n/2) (by omega)
      omega
    _ = 2^(n/2 + n/2) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem cost (N k : ℕ) (hk : k < N) :
    (k * (2^N * 2^N)) * (N*N*(k+1)+1) < 2^(8*N) := by
  have hN : N < 2^N := Nat.lt_two_pow_self
  have first : k * (2^N * 2^N) ≤ 2^(3*N) := by
    rw [pow_mul']
    calc
      _ ≤ 2^N * (2^N * 2^N) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have second : N*N*(k+1)+1 ≤ 2^(4*N) := by
    rw [pow_mul']
    have h : N*N*(k+1) ≤ (2^N)^3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul hN.le hN.le) (by omega)
    calc
      _ ≤ (2^N)^3 + (2^N)^3 := Nat.add_le_add h (one_le_pow₀ (by omega))
      _ = (2^N)^3 * 2 := by ring
      _ ≤ (2^N)^3 * 2^N := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ 2^(3*N) * 2^(4*N) := Nat.mul_le_mul first second
    _ = 2^(3*N + 4*N) := (pow_add _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem growth_of_le (n : ℕ) (hn : 16 ≤ n) :
    let N := 2^n
    let k := n
    let r := 2^(n/2)
    (k * (2^N * 2^N))^r * (N*N*(k+1)+1)^r * k^(N*N) < (k+1)^(N*N) := by
  let N := 2^n
  let k := n
  let r := 2^(n/2)
  have hk : 0 < k := by unfold k; omega
  have hr : 0 < r := by unfold r; positivity
  have block : (8*N*r)*k ≤ N*N := by
    calc
      _ = (8*n*r)*N := by unfold k; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (scale n hn)
  change (k * (2^N * 2^N))^r * (N*N*(k+1)+1)^r * k^(N*N) < (k+1)^(N*N)
  rw [← mul_pow]
  apply lt_of_lt_of_le _ (gain k (N*N) (8*N*r) hk block)
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  rw [pow_mul (2 : ℕ) (8*N) r]
  exact Nat.pow_lt_pow_left (cost N k Nat.lt_two_pow_self) hr.ne'

theorem growth : ∀ᶠ n : ℕ in atTop,
    let N := 2^n
    let k := n
    let r := 2^(n/2)
    (k * (2^N * 2^N))^r * (N*N*(k+1)+1)^r * k^(N*N) < (k+1)^(N*N) := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  exact growth_of_le n hn

end Eto.Hidden

#print axioms Eto.Hidden.growth_of_le
#print axioms Eto.Hidden.growth
