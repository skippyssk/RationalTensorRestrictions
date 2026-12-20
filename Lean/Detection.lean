import GlobalTest

/-!
# Detection by signed integer tests

A rational approximation can have a large additive error divisible by a
power of two. A signed sum of the remaining errors is strictly smaller
than one once the power of two dominates the number of coordinates.
The same modulus exceeds the absolute value of the integer target sum,
forcing that sum to vanish. No bound on the complexity of the rational
approximation is required.
-/

namespace Eto
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

variable {X : Type} [Fintype X]

/-- Finite version. The precision needs to exceed the sum of a bit bound
on the number of coordinates and a bit bound on the largest entry. -/
theorem signed_detection {a k b : ℕ} (v : X → ℤ) (F : X → ℚ)
    (size : Fintype.card X ≤ 2^a) (bound : ∀ x, |v x| ≤ (2:ℤ)^k)
    (bits : a+k < b) (err : ∀ x, Error b ((v x : ℚ) - F x))
    (e : X → ℤ) (he : ∀ x, |e x| ≤ 1)
    (kills : ∑ x, (e x : ℚ) * F x = 0) :
    ∑ x, e x * v x = 0 := by
  choose z hz using err
  let s := ∑ x, e x * v x
  let m := ∑ x, e x * z x
  have unit (x : X) : |(e x : ℚ)| ≤ 1 := by exact_mod_cast he x
  have card : Finset.univ.card (α := X) ≤ 2^a := by simpa using size
  have small : |(s : ℚ) - 2^b * m| < 1 := by
    let δ (x : X) := (e x : ℚ) * (((v x : ℚ) - F x) - 2^b * z x)
    have eq : ∑ x, δ x = (s : ℚ) - 2^b * m := by
      simp only [δ,mul_sub,Finset.sum_sub_distrib,kills,sub_zero,
        mul_left_comm (_ : ℚ) ((2:ℚ)^b),← Finset.mul_sum,s,m,Int.cast_sum,Int.cast_mul]
    have each (x : X) : |δ x| ≤ ((2:ℚ)^b)⁻¹ := by
      unfold δ
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit x)).trans (hz x)
    rw [← eq]
    refine (abs_sum_bound (fun x _ => each x) (by positivity) card).trans_lt ?_
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ one_lt_two (by omega))
  have exact' : s = 2^b*m := by
    have h : |s - 2^b*m| < 1 := by exact_mod_cast small
    obtain ⟨_,_⟩ := abs_lt.mp h
    omega
  have mag : |s| < (2:ℤ)^b := by
    have each (x : X) : |(e x : ℚ) * v x| ≤ 2^k := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unit x)).trans (by exact_mod_cast bound x)
    have h : |(s : ℚ)| ≤ 2^a * 2^k := by
      simp only [s,Int.cast_sum,Int.cast_mul]
      exact abs_sum_bound (fun x _ => each x) (by positivity) card
    rw [← pow_add] at h
    have h' : |s| ≤ (2:ℤ)^(a+k) := by exact_mod_cast h
    exact h'.trans_lt (pow_lt_pow_right₀ one_lt_two bits)
  have hm : m = 0 := by
    by_contra ne
    have : 1 ≤ |m| := by
      have := abs_pos.mpr ne
      omega
    rw [exact',abs_mul,abs_of_pos (show 0 < (2:ℤ)^b by positivity)] at mag
    exact mag.not_ge (le_mul_of_one_le_right (by positivity) this)
  change s = 0
  rw [exact',hm,mul_zero]

/-- Explicit uniform threshold. It suffices that c strictly exceed
card X plus a bit bound on the largest coefficient of t. -/
theorem detection_of_bound (t : X → ℤ) {k : ℕ}
    (ht : ∀ x, |t x| ≤ (2:ℤ)^k) {c n : ℕ}
    (hc : Fintype.card X + k < c) (hn : 0 < n)
    (F : (Fin n → X) → ℚ)
    (err : ∀ x, Error (c*n) (((tpow t n x : ℤ) : ℚ) - F x))
    (e : (Fin n → X) → ℤ) (he : ∀ x, |e x| ≤ 1)
    (kills : ∑ x, (e x : ℚ) * F x = 0) :
    ∑ x, e x * tpow t n x = 0 := by
  refine signed_detection (tpow t n) F (card_words X n) (k := k*n) ?_ ?_ err e he kills
  · intro x
    rw [tpow_apply,Finset.abs_prod,pow_mul]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => |t (x i)|)
        (g := fun _ => (2:ℤ)^k) (fun _ _ => abs_nonneg _) (fun i _ => ht (x i))
  · rw [← add_mul]
    exact Nat.mul_lt_mul_of_pos_right hc hn

/-- Once c reaches a threshold depending only on t and its domain,
every positive power admits detection by all signed integer tests. -/
theorem detection (t : X → ℤ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {c n : ℕ}, C ≤ c → 0 < n →
      ∀ F : (Fin n → X) → ℚ,
        (∀ x, Error (c*n) (((tpow t n x : ℤ) : ℚ) - F x)) →
        ∀ e : (Fin n → X) → ℤ, (∀ x, |e x| ≤ 1) →
          (∑ x, (e x : ℚ) * F x = 0) → ∑ x, e x * tpow t n x = 0 := by
  obtain ⟨k,hk⟩ := bound_exists (fun x => (t x : ℚ))
  have h : ∀ x, |t x| ≤ (2:ℤ)^k := fun x => by exact_mod_cast hk x
  exact ⟨Fintype.card X + k + 1, Nat.succ_pos _, fun {_ _} hc hn =>
    detection_of_bound t h hc hn⟩

end Eto

#print axioms Eto.signed_detection
#print axioms Eto.detection_of_bound
#print axioms Eto.detection
