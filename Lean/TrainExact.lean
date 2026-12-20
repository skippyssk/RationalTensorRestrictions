import TrainResult
import FullForward
import FullReverse

/-! For an exact comparison the short-test budget is unnecessary.
A single alphabet of binary matrices works simultaneously at every
degree and every height, using all words of the indicated degree. -/

namespace Eto.Trains
open Filter Real
open OAI.NumberTheory.Transcendence.Tensor

private theorem bit_limit {q rate m : ℕ} (hr : 0 < rate) (hq : rate ≤ q)
    (size : (m : ℝ) ≤ exp (log 2 / (2*rate) * q)) : m ≤ 2^(q/rate) := by
  have h : q ≤ 2*rate*(q/rate) := by
    have e := Nat.mod_add_div q rate
    have f := Nat.mod_lt q hr
    have g : rate ≤ rate*(q/rate) :=
      Nat.le_mul_of_pos_right rate ((Nat.le_div_iff_mul_le hr).mpr (by simpa using hq))
    rw [mul_assoc]
    omega
  have h' : (m : ℝ) ≤ 2^(q/rate) := by
    refine size.trans ?_
    conv_rhs => rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have le : (q : ℝ) ≤ 2*rate*((q/rate : ℕ) : ℝ) := by exact_mod_cast h
    have nonneg := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    exact (mul_le_mul_of_nonneg_left le nonneg).trans_eq (by ring)
  exact_mod_cast h'

theorem span_forms {X W : Type} [Fintype X] [Fintype W] (v : X → ℤ)
    (z : W → X → ℤ) (b : W → ℚ)
    (eq : ∀ x, (v x : ℚ) = ∑ i, b i * z i x) {bits : ℕ}
    (cap : Fintype.card W ≤ 2^bits) (l d : ℕ) : Forms v z bits l d := by
  classical
  refine ⟨Finset.univ,?_,by simp,?_⟩
  · rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left cap d
  · intro f _ zero
    apply (integral_span_iff (tpow v d) (fun w : Fin d → W =>
      sequence (fun i => z (w i)))).mpr _ f (fun w => zero w (Finset.mem_univ _))
    refine ⟨fun w => ∏ i, b (w i),fun x => ?_⟩
    simp only [tpow_apply,Int.cast_prod,eq,Fintype.prod_sum,Finset.prod_mul_distrib,sequence]

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

theorem exact_forms
    (cmp : ExactRestriction (fun a => (t a : ℚ)) (fun b => (u b : ℚ)))
    (rate : ℕ) (hr : 0 < rate) :
    ∀ᶠ q : ℕ in atTop, ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J q),
      ∀ d : ℕ, 0 < d → ∀ l : ℕ,
      Forms (tpow t q) (fun i => contract u (M i)) (q/rate) l d := by
  have h : 0 < log 2 / (2*(rate:ℝ)) :=
    div_pos (log_pos (by norm_num)) (by positivity)
  filter_upwards [eventually_ge_atTop rate, fullMasks_of_exact cmp _ h] with q hq masks
  obtain ⟨W,inst,M,size,_,test⟩ := masks
  obtain ⟨b,eq⟩ := (integral_span_iff (tpow t q) (fun i => contract u (M i))).mp test
  exact ⟨W,inst,M,fun d _ l => span_forms _ _ b eq (bit_limit hr hq size) l d⟩

end Eto.Trains

#print axioms Eto.Trains.exact_forms
