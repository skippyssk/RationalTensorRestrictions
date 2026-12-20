import Basis
import MinorHeight
import Pivot
import MaskGap

/-! # A finite threshold for every family

For a fixed list of K binary images at power n, testing up to C n K bits
suffices, with C depending only on the supply. This includes rank-deficient
lists. The proof first picks independent rows, then clears a square minor.
-/
namespace Eto
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

theorem Pivot.complete {A W : Type} [Fintype A] [Fintype W] {H d : ℕ}
    (R : W → A → ℤ) (v : A → ℤ) (size : Fintype.card W ≤ 2^d)
    (small : ∀ i a, |R i a| ≤ 2^H)
    (test : Pivot.Short R v ((d+H)*Fintype.card W)) :
    ∀ e : A → ℤ, (∀ w, ∑ a, e a * R w a = 0) → ∑ a, e a * v a = 0 := by
  obtain ⟨B,fB,dB,s,b,cnt,inj,_,det,all⟩ := choose_minor R
  have coords := Pivot.of_adjugate (R := fun i => R (s i)) inj det
    (minor_height _ b (cnt.trans size) (fun i => small (s i)))
  have restricted : Pivot.Short (fun i => R (s i)) v ((d+H)*Fintype.card B) := by
    intro e he hz
    exact test e (fun a => (he a).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ cnt))) (all e hz)
  exact fun e he => coords.full_tight restricted e (fun i => he (s i))

variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {n : ℕ}

/-- An integer upper bound on the base-two logarithm of the mass plus one. -/
def rate (u : (∀ p,J p) → ℤ) : ℕ :=
  1 + Nat.log 2 (∑ b, |u b|).toNat

theorem mass_rate (u : (∀ p,J p) → ℤ) : (∑ b, |u b|) ≤ (2:ℤ)^(rate u) := by
  apply (Int.self_le_toNat _).trans
  unfold rate
  rw [add_comm]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (∑ b, |u b|).toNat).le

theorem enough {W : Type} [Fintype W]
    (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (M : W → SiteMatrices I J n)
    (size : Fintype.card W ≤ 2^n) (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (test : Pivot.Short (fun w => contract u (M w)) (tpow t n)
      ((1+rate u)*n*Fintype.card W)) :
    ∀ e : Words I n → ℤ, (∀ w, ∑ a, e a * contract u (M w) a = 0) →
      ∑ a, e a * tpow t n a = 0 := by
  rw [add_mul,one_mul] at test
  apply Pivot.complete _ _ size _ test
  intro i a
  rw [pow_mul]
  exact (ShortMasks.contract_bound u (M i) (bit i) a).trans
    (pow_le_pow_left₀ (by positivity) (mass_rate u) _)

def FiniteMasks (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧ Fintype.card W ≤ 2^n ∧
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
      Pivot.Short (fun w => contract u (M w)) (tpow t n)
        ((1+rate u)*n*Fintype.card W)

theorem finite_iff (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) :
    FiniteMasks t u ↔ FullMasks t u := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with n hn
    obtain ⟨W,inst,M,cnt,size,bit,test⟩ := hn
    exact ⟨W,inst,M,cnt,bit,enough t u M size bit test⟩
  · intro h ε he
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    filter_upwards [h (min ε (Real.log 2)) (lt_min he hp)] with n hn
    obtain ⟨W,inst,M,cnt,bit,all⟩ := hn
    have le (r : ℝ) (hr : min ε (Real.log 2) ≤ r) :
        (Fintype.card W : ℝ) ≤ Real.exp (r*n) :=
      cnt.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (by positivity)))
    refine ⟨W,inst,M,le _ (min_le_left _ _),?_,bit,fun e _ => all e⟩
    have two := le _ (min_le_right _ _)
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)] at two
    exact_mod_cast two

theorem exact_iff_finite [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]
    (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ FiniteMasks t u :=
  (two_mask_orders t u).2.trans (finite_iff t u).symm

end Eto
