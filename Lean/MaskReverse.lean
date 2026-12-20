import MaskBase
import Spectrum

/-!
# Short mask tests give dyadic comparison

We apply the integer Fourier theorem from Spectrum directly to the rows
of contractions. The uniform exponential choice of precision follows the
argument of ActualFourier. Here all rows and tests are ordinary integers,
and the alphabet sets may be empty. One site carries the dyadic scalar
for each summand.
-/

namespace Eto.ShortMasks
open Filter Finset
open OAI.NumberTheory.Transcendence.Tensor

private theorem scaled_error {W : Type} [Fintype W] (b Y : W → ℤ) (t z : ℤ)
    {a k d : ℕ} (ak : a ≤ k)
    (hz : |2^d * (t - 2^k * z) - ∑ j, b j * Y j| * 2^k < 2^d) :
    |(t:ℝ) - (∑ j, (b j : ℝ) / 2^d * (Y j : ℝ)) -
      2^a * ((2^(k-a)*z : ℤ) : ℝ)| ≤ ((2:ℝ)^a)⁻¹ := by
  have hh : |(2:ℝ)^d * (t - 2^k * z) - ∑ j, (b j : ℝ) * Y j| * 2^k < (2:ℝ)^d := by
    exact_mod_cast hz
  have hD : (0:ℝ) < 2^d := by positivity
  have ht : (t:ℝ) - (∑ j, (b j : ℝ) / 2^d * (Y j : ℝ)) -
      2^a * ((2^(k-a)*z : ℤ) : ℝ) =
      ((2:ℝ)^d * (t - 2^k * z) - ∑ j, (b j : ℝ) * Y j) / 2^d := by
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_mul_eq_mul_div,← Finset.sum_div]
    rw [← mul_assoc (2^a : ℝ),← pow_add,Nat.add_sub_of_le ak]
    field_simp
    ring
  rw [ht,abs_div,abs_of_pos hD,div_le_iff₀ hD,le_inv_mul_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ak)
    (abs_nonneg _)).trans hh.le

private theorem attach_height {k : ℕ} {b m : ℤ} (hb : |b| < 2^(17*k))
    (hm : m = 0 ∨ m = 1) (A : Prop) [Decidable A] :
    Height (17*k) ((if A then (b : ℝ) / 2^(16*k) else 1) * m) := by
  have one : (1:ℝ) ≤ 2^(17*k) := one_le_pow₀ (by norm_num)
  rcases hm with rfl|rfl
  · simp only [Int.cast_zero,mul_zero]
    exact ⟨by simp,0,Nat.zero_le _,0,by simp⟩
  rw [Int.cast_one,mul_one]
  split
  · refine ⟨?_,16*k,by omega,b,?_⟩
    · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(16*k))]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
        (by exact_mod_cast hb.le)
    · field_simp
  exact ⟨by simpa using one,0,Nat.zero_le _,1,by simp⟩

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
  [∀ p,Fintype (J p)] {n : ℕ}

theorem contract_bound (u : (∀ p,J p) → ℤ) (M : SiteMatrices I J n)
    (hM : ∀ p i j, M p i j = 0 ∨ M p i j = 1) (a : Words I n) :
    |contract u M a| ≤ (∑ b, |u b|)^n := by
  have eq : (∑ b, |u b|)^n = ∑ s : Words J n, ∏ i, |u (s i)| := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      Fintype.prod_sum (fun (_ : Fin n) (b : ∀ p,J p) => |u b|)
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul,abs_prod,abs_prod]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  rcases hM p (fun i => a i p) (fun i => s i p) with h|h <;> simp [h]

private theorem attach (p₀ : P) (u : (∀ p,J p) → ℤ) (M : SiteMatrices I J n)
    (r : ℝ) (a : Words I n) :
    (∑ s : Words J n,
      (∏ p, ((if p = p₀ then r else 1) * (M p (fun i => a i p) (fun i => s i p) : ℝ))) *
        ∏ i, ((u (s i) : ℚ) : ℝ)) = r * (contract u M a : ℝ) := by
  simp only [contract,Int.cast_sum,Int.cast_mul,Int.cast_prod,Rat.cast_intCast,
    prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,Finset.mul_sum]
  exact sum_congr rfl fun s _ => by rw [mul_assoc,mul_comm _ (∏ i, (u (s i) : ℝ))]

variable [Nonempty P] [∀ p,Fintype (I p)]

/-- The masks may depend on both the test height rate and the copy rate.
We first choose an exponential bound for every full array and row, then
invoke the test at thirteen times that bound. -/
theorem dyadic {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ} (h : ShortMasks t u) :
    Dyadic (fun a => (t a : ℚ)) (fun b => (u b : ℚ)) := by
  intro ε he c hc
  let d := Fintype.card (∀ p,I p)
  let mass := ∑ b, |u b|
  let C := max c (max d mass.toNat)
  have cc : c ≤ C := le_max_left _ _
  have cp : 0 < C := hc.trans_le cc
  have hd : d ≤ C := le_max_of_le_right (le_max_left _ _)
  have hx : mass.toNat ≤ C := le_max_of_le_right (le_max_right _ _)
  have bm : mass ≤ (2:ℤ)^C := by
    apply (Int.self_le_toNat mass).trans
    exact_mod_cast hx.trans (Nat.lt_two_pow_self.le)
  have logpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let δ := Real.log 2 * min ε 1
  have hp : 0 < δ := mul_pos logpos (lt_min he zero_lt_one)
  refine ⟨17*C,?_⟩
  filter_upwards [h (13*C) δ hp,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨W,fw,M,cnt,bit,test⟩ := hn
  have count (r : ℝ) (hr : min ε 1 ≤ r) :
      (Fintype.card W : ℝ) ≤ (2:ℝ)^(r*n) := by
    apply cnt.trans
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
    unfold δ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) logpos.le
  have terms : Fintype.card W ≤ 2^(C*n) := by
    have cnt' := count C ((min_le_right ε 1).trans (by exact_mod_cast cp))
    rw [← Nat.cast_mul, Real.rpow_natCast] at cnt'
    exact_mod_cast cnt'
  have size : Fintype.card (Words I n) ≤ 2^(C*n) := by
    change Fintype.card (Fin n → ∀ p,I p) ≤ _
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (hd.trans Nat.lt_two_pow_self.le) _
  have entries (w : W) (a : Words I n) : |contract u (M w) a| ≤ (2:ℤ)^(C*n) := by
    rw [pow_mul]
    exact (contract_bound u (M w) (bit w) a).trans (pow_le_pow_left₀ (by positivity) bm n)
  obtain ⟨b,z,hb,err⟩ := Tensor.Fourier.dyadic (fun w => contract u (M w)) (tpow t n)
    (C*n) (Nat.mul_pos cp hn0) size terms entries (by
      intro e hsum
      apply test e
      intro a
      rw [mul_assoc]
      exact (single_le_sum (f := fun i => |e i|) (fun _ _ => abs_nonneg _)
        (mem_univ a)).trans hsum)
  let p₀ : P := Classical.arbitrary _
  refine ⟨W,fw,fun w p i j =>
      (if p = p₀ then (b w : ℝ) / 2^(16*(C*n)) else 1) * M w p i j,
    fun a => 2^(C*n-c*n) * z a, count ε (min_le_left _ _),?_,?_⟩
  · intro w p i j
    rw [mul_assoc]
    exact attach_height (hb w) (bit w p i j) _
  · intro a
    have target : (∏ i, ((t (a i) : ℚ) : ℝ)) = ((tpow t n a : ℤ) : ℝ) := by
      simp
    rw [target]
    simp only [attach]
    exact scaled_error b (fun w => contract u (M w) a) _ _ (Nat.mul_le_mul_right n cc) (err a)

end Eto.ShortMasks

#print axioms Eto.ShortMasks.dyadic
