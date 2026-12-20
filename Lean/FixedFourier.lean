import MaskReverse
import Pivot
import OAI.NumberTheory.RankCircuits.Modular.Comparison

/-! # Fourier approximation on the given list of masks

The size limit here is exponential. The conclusion preserves every
contraction, using one common dyadic denominator for the scalar weights.
-/

namespace Eto
open Finset
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

private theorem rational_error {W : Type} [Fintype W] (b Y : W → ℤ) (t z : ℤ)
    {a k d : ℕ} (ak : a ≤ k)
    (hz : |2^d * (t - 2^k * z) - ∑ j, b j * Y j| * 2^k < 2^d) :
    Error a ((t : ℚ) - ∑ j, (b j : ℚ) / 2^d * (Y j : ℚ)) := by
  refine ⟨2^(k-a)*z, ?_⟩
  have hh : |(2:ℚ)^d * (t - 2^k * z) - ∑ j, (b j : ℚ) * Y j| * 2^k < (2:ℚ)^d := by
    exact_mod_cast hz
  have hD : (0:ℚ) < 2^d := by positivity
  have ht : (t:ℚ) - (∑ j, (b j : ℚ) / 2^d * (Y j : ℚ)) -
      2^a * ((2^(k-a)*z : ℤ) : ℚ) =
      ((2:ℚ)^d * (t - 2^k * z) - ∑ j, (b j : ℚ) * Y j) / 2^d := by
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_mul_eq_mul_div,← Finset.sum_div]
    rw [← mul_assoc (2^a : ℚ),← pow_add,Nat.add_sub_of_le ak]
    field_simp
    ring
  rw [ht,abs_div,abs_of_pos hD,div_le_iff₀ hD,le_inv_mul_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ak)
    (abs_nonneg _)).trans hh.le

theorem fixed_fourier {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ) (c : ℕ) (hc : 0 < c) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ (W : Type) [Fintype W] (M : W → SiteMatrices I J n),
      Fintype.card W ≤ 2^n →
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) →
      Pivot.Short (fun w => contract u (M w)) (tpow t n) ((13*C)*n) →
      ∃ b : W → ℤ, (∀ w, |b w| < 2^(17*(C*n))) ∧
        ∀ a : Words I n, Error (c*n) (((tpow t n a : ℤ) : ℚ) -
          ∑ w, ((b w : ℚ) / 2^(16*(C*n))) * (contract u (M w) a : ℚ)) := by
  let d := Fintype.card (∀ p, I p)
  let mass := ∑ b, |u b|
  let C := max c (max d mass.toNat)
  have cc : c ≤ C := le_max_left _ _
  have cp : 0 < C := hc.trans_le cc
  have hd : d ≤ C := le_max_of_le_right (le_max_left _ _)
  have hx : mass.toNat ≤ C := le_max_of_le_right (le_max_right _ _)
  have bm : mass ≤ (2:ℤ)^C := by
    apply (Int.self_le_toNat mass).trans
    exact_mod_cast hx.trans Nat.lt_two_pow_self.le
  refine ⟨C,cp,?_⟩
  intro n hn W inst M card bit test
  have terms : Fintype.card W ≤ 2^(C*n) :=
    card.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ cp))
  have size : Fintype.card (Words I n) ≤ 2^(C*n) := by
    change Fintype.card (Fin n → ∀ p,I p) ≤ _
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (hd.trans Nat.lt_two_pow_self.le) _
  have entries (w : W) (a : Words I n) : |contract u (M w) a| ≤ (2:ℤ)^(C*n) := by
    rw [pow_mul]
    exact (ShortMasks.contract_bound u (M w) (bit w) a).trans
      (pow_le_pow_left₀ (by positivity) bm n)
  obtain ⟨b,z,hb,err⟩ := Tensor.Fourier.dyadic (fun w => contract u (M w)) (tpow t n)
    (C*n) (Nat.mul_pos cp hn) size terms entries (by
      intro e hsum
      apply test e
      intro a
      rw [mul_assoc]
      exact (single_le_sum (f := fun i => |e i|) (fun _ _ => abs_nonneg _)
        (mem_univ a)).trans hsum)
  exact ⟨b,hb,fun a => rational_error b (fun w => contract u (M w) a)
    (tpow t n a) (z a) (Nat.mul_le_mul_right n cc) (err a)⟩

end Eto

#print axioms Eto.fixed_fourier
