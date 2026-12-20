import RingHard
import FixedFourier

/-! # Extracting an exact diagonal correction from one common path lift can fail

The output is the all-ones tensor, which separately admits a one-step
restriction. The lower bound is for correcting this particular approximate
output by a rational linear combination of binary product filters.
-/
namespace Eto.Hidden
open Filter Eto.Support Eto.RingNet Eto.Angle
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Chain (Bits ones)

theorem bad_lifts (c : ℕ) (hc : 0 < c) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (M : Fin n → SiteMatrices Bits Source n) (b : Fin n → ℤ),
      (∀ w, |b w| < 2^(17*(C*n))) ∧
      (∀ w p x s, ringMask (M w) p x s = 0 ∨ ringMask (M w) p x s = 1) ∧
      let Z := approximate tri (fun j => (b j : ℚ) / 2^(16*(C*n))) (fun j => ringMask (M j))
      Near ones c (16*C) n Z ∧
      Slack (I := fun p => Fin n → Bits p) (Fin n → Fin 2) n Z ∧
      NoFilters Z := by
  obtain ⟨C,hC,build⟩ := fixed_fourier ones y c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [resistant_families (13*C) 1 zero_lt_one,eventually_gt_atTop 0] with n hn hp
  obtain ⟨_,M,bit,t,hard⟩ := hn
  obtain ⟨b,hb,err⟩ := build n hp (Fin n) M
    (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le) bit t
  let α (j : Fin n) : ℚ := (b j : ℚ) / 2^(16*(C*n))
  refine ⟨M,b,hb,fun w => ring_binary _ (bit w),?_,?_,no_filters hard bit α⟩
  · constructor
    · intro x
      let a : Words Bits n := fun i p => x p i
      refine ⟨∑ w, b w * contract y (M w) a,?_⟩
      change approximate tri α _ (fun p i => a i p) * _ = _
      rw [read_image, mul_assoc 16 C n,Finset.sum_mul,Int.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold α
      rw [Int.cast_mul,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
    · intro x
      let a : Words Bits n := fun i p => x p i
      change Error _ (_ - approximate tri α _ (fun p i => a i p))
      rw [read_image]
      exact err a
  · have e := slack_approximate (E := Fin 2) α (fun w => ringMask (M w))
    rw [Fintype.card_fin,max_eq_right hp] at e
    exact e

theorem simultaneous_failure (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ c H : ℕ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ Real.exp (ε*n) ∧
    ∃ Z : Grid Bits n → ℚ, Near ones c H n Z ∧
      Slack (I := fun p => Fin n → Bits p) (Fin n → Fin 2) n Z ∧
      NoFilters Z ∧
      ∀ e : Grid Bits n → ℤ, (∀ a, |e a| ≤ (2:ℤ)^(L*n)) →
        (∑ a, (e a : ℚ) * Z a = 0) → ∑ a, e a * entry ones a = 0 := by
  obtain ⟨c,hc,detect⟩ := short_precision ones L
  obtain ⟨C,_,ev⟩ := bad_lifts c hc
  refine ⟨c,16*C,hc,?_⟩
  filter_upwards [ev,Chain.near_quadratic ε he,eventually_gt_atTop 0] with n hn h hp
  obtain ⟨M,b,_,_,near,slack,no⟩ := hn
  exact ⟨h.1,_,near,slack,no,detect n hp _ near.2⟩

end Eto.Hidden
