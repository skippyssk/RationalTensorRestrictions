import Detection
import SignedTransfer
import PowerBudget

/-! # Detection by integer rows of bounded exponential height

The same extra bits cover both estimates, since the low error and
the integer target are tested against the same row.
-/
namespace Eto
open OAI.NumberTheory.RankCircuits.Modular
open Support

theorem short_detection {X : Type} [Fintype X] {a k l b : ℕ} (v : X → ℤ) (F : X → ℚ)
    (size : Fintype.card X ≤ 2^a) (bound : ∀ x, |v x| ≤ (2:ℤ)^k)
    (bits : a+k+l < b) (err : ∀ x, Error b ((v x : ℚ) - F x))
    (e : X → ℤ) (he : ∀ x, |e x| ≤ (2:ℤ)^l)
    (kills : ∑ x, (e x : ℚ) * F x = 0) : ∑ x, e x * v x = 0 := by
  choose z hz using err
  let s := ∑ x, e x * v x
  let m := ∑ x, e x * z x
  have hrow (x : X) : |(e x : ℚ)| ≤ 2^l := by exact_mod_cast he x
  have card : Finset.univ.card (α := X) ≤ 2^a := by simpa using size
  have small : |(s : ℚ) - 2^b * m| < 1 := by
    let δ (x : X) := (e x : ℚ) * (((v x : ℚ) - F x) - 2^b * z x)
    have eq : ∑ x, δ x = (s : ℚ) - 2^b * m := by
      simp only [δ,mul_sub,Finset.sum_sub_distrib,kills,sub_zero,
        mul_left_comm (_ : ℚ) ((2:ℚ)^b),← Finset.mul_sum,s,m,Int.cast_sum,Int.cast_mul]
    have each (x : X) : |δ x| ≤ (2:ℚ)^l * ((2:ℚ)^b)⁻¹ := by
      unfold δ
      rw [abs_mul]
      exact mul_le_mul (hrow x) (hz x) (abs_nonneg _) (by positivity)
    rw [← eq]
    refine (abs_sum_bound (fun x _ => each x) (by positivity) card).trans_lt ?_
    rw [← mul_assoc, ← pow_add, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ one_lt_two (by omega))
  have exact' : s = 2^b*m := by
    have h : |s - 2^b*m| < 1 := by exact_mod_cast small
    obtain ⟨_,_⟩ := abs_lt.mp h
    omega
  have mag : |s| < (2:ℤ)^b := by
    have each (x : X) : |(e x : ℚ) * v x| ≤ 2^l * 2^k := by
      rw [abs_mul]
      exact mul_le_mul (hrow x) (by exact_mod_cast bound x) (abs_nonneg _) (by positivity)
    have h : |(s : ℚ)| ≤ 2^a * (2^l * 2^k) := by
      simp only [s,Int.cast_sum,Int.cast_mul]
      exact abs_sum_bound (fun x _ => each x) (by positivity) card
    rw [← pow_add, ← pow_add] at h
    have h' : |s| ≤ (2:ℤ)^(a+(l+k)) := by exact_mod_cast h
    exact h'.trans_lt (pow_lt_pow_right₀ one_lt_two (by omega))
  have hm : m = 0 := by
    by_contra ne
    have : 1 ≤ |m| := by
      have := abs_pos.mpr ne
      omega
    rw [exact',abs_mul,abs_of_pos (show 0 < (2:ℤ)^b by positivity)] at mag
    exact mag.not_ge (le_mul_of_one_le_right (by positivity) this)
  change s = 0
  rw [exact',hm,mul_zero]

theorem short_precision {P : Type} [Fintype P] [DecidableEq P]
    {I : P → Type} [∀ p, Fintype (I p)] (t : (∀ p,I p) → ℤ) (L : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : Grid I n → ℚ,
      (∀ x, Error (c*n) ((entry t x : ℚ) - F x)) →
      ∀ e : Grid I n → ℤ, (∀ x, |e x| ≤ (2:ℤ)^(L*n)) →
        (∑ x, (e x : ℚ)* F x = 0) → ∑ x, e x * entry t x = 0 := by
  obtain ⟨c,hc,budget⟩ := power_precision t
  refine ⟨c+L,by omega,fun n hn F err e he kills => ?_⟩
  obtain ⟨a,k,size,bound,bits⟩ := budget n hn
  exact short_detection (entry t) F size bound (by rw [add_mul]; omega) err e he kills

end Eto

#print axioms Eto.short_detection
#print axioms Eto.short_precision
