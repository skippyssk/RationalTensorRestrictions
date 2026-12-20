import RowGap

/-! Integer carries with a prescribed bit bound on the final coefficient vector. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {X W : Type} [Fintype W] {A : W → X → ℤ} {t : X → ℤ} {m a q k R : ℕ}

theorem linear_cap {w : W → ℤ} {B : ℤ} (h : ∀ i, 0 ≤ w i ∧ w i < B)
    (A : W → X → ℤ) (x : X) :
    |∑ i, w i*A i x| ≤ (B-1)*∑ i, |A i x| := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (h i).1]
  exact mul_le_mul_of_nonneg_right (by have := h i; omega) (abs_nonneg _)

theorem digit_bound {z B : ℤ} (pos : 0 < B) (A : W → X → ℤ) (x : X)
    {w : W → ℤ} (hw : ∀ i, 0 ≤ w i ∧ w i < B)
    (he : |B*z + ∑ i, w i*A i x| < B + ∑ i, |A i x|) :
    |z| ≤ ∑ i, |A i x| := by
  have hs := linear_cap hw A x
  have key := abs_sub_le (B*z + ∑ i, w i*A i x) 0 (∑ i, w i*A i x)
  rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_right,abs_mul,abs_of_pos pos] at key
  have e : |z| < 1 + ∑ i, |A i x| := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith
  omega

theorem round_cap (A : W → X → ℤ) (x : X) (c : W → ℤ) {B y : ℤ}
    (pos : 0 < B) (err : |B*y - ∑ i, c i*A i x| < B) :
    |y - ∑ i, (c i / B)*A i x| ≤ ∑ i, |A i x| := by
  let w (i : W) := c i % B
  have hw (i) : 0 ≤ w i ∧ w i < B :=
    ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  rw [← abs_neg]
  apply digit_bound pos A x hw
  have eq : B * -(y - ∑ i, (c i / B)*A i x) + ∑ i, w i*A i x =
      -(B*y - ∑ i, c i*A i x) := by
    rw [mul_neg,mul_sub,mul_sum,neg_sub,neg_sub,sub_add_eq_add_sub,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← add_mul,add_comm]
    exact congrArg (· * A i x) (Int.emod_add_mul_ediv _ _)
  rw [eq,abs_neg]
  exact err.trans_le (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))



def Tight (A : W → X → ℤ) (t : X → ℤ) (m R : ℕ) :=
  ∃ (v z : X → ℤ) (b : W → ℤ),
    (∀ i, 0 ≤ b i ∧ b i < 2^m) ∧
    SmallMod A v R ∧ SmallMod A z R ∧
    ∀ x, (R:ℤ)*t x = v x + 2^m*z x + ∑ i, b i*A i x

theorem carry (sp : 0 < R)
    (sz : ∀ x, (R:ℤ)*|t x| < 2^m)
    (z : X → ℤ) (c : W → ℤ) (hc : ∀ x,
      |(R:ℤ)*(t x-2^m*z x) - ∑ i, c i*A i x| ≤ ∑ i, |A i x|) :
    Tight A t m R := by
  let v x := (R:ℤ)*(t x-2^m*z x) - ∑ i, c i*A i x
  let Z x := (R:ℤ)*z x + ∑ i, (c i / 2^m)*A i x
  let b i := c i % 2^m
  have pos : 0 < (2:ℤ)^m := by positivity
  have hb (i) : 0 ≤ b i ∧ b i < 2^m :=
    ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  have eq (x) : (R:ℤ) * t x = v x + 2^m*Z x + ∑ i, b i*A i x := by
    have rel : ∑ i, c i*A i x =
        (∑ i, b i*A i x) + (2:ℤ)^m*(∑ i, (c i/2^m)*A i x) := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc,← add_mul]
      exact congrArg (· * A i x) (Int.emod_add_mul_ediv _ _).symm
    unfold v Z
    rw [rel]
    ring
  refine ⟨v,Z,b,hb,⟨hc,fun i => -c i,?_⟩,⟨?_,fun i => c i/2^m,?_⟩,eq⟩
  · intro x
    simp [v,neg_mul]
  · intro x
    apply digit_bound pos A x hb
    have key : 2^m*Z x + ∑ i, b i*A i x = (R:ℤ)*t x - v x := by
      rw [eq x]
      ring
    rw [key]
    have he := abs_sub_le ((R:ℤ)*t x) 0 (v x)
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity : (0:ℤ) < R)] at he
    exact he.trans_lt (add_lt_add_of_lt_of_le (sz x) (hc x))
  · intro x
    simp [Z]

variable [Fintype X]

theorem tight_of_short {m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m)
    (dim : Fintype.card X ≤ 2^m) (terms : Fintype.card W ≤ 2^m)
    (entries : ∀ i j, |A i j| ≤ 2^m)
    (ht : ∀ j, (|t j| + 1) * 2^a ≤ 2^m)
    (test : ∀ e : X → ℤ, (∀ j, |e j| ≤ 2^(13*m)) →
      (∀ i, ∑ j, e j * A i j = 0) → ∑ j, e j * t j = 0) :
    ∀ R : ℕ, 0 < R → R ≤ 2^a → Tight A t m R := by
  obtain ⟨b,z,_,err⟩ := Tensor.Fourier.dyadic A t m hm dim terms entries (by
    intro e hsum
    apply test e
    intro j
    exact (single_le_sum (f := fun j => |e j|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans hsum)
  intro R sp le
  have sz (x) : (R:ℤ)*|t x| < 2^m := by
    rw [mul_comm]
    apply lt_of_lt_of_le _ (ht x)
    have step : (R:ℤ) ≤ 2^a := by exact_mod_cast le
    exact (mul_lt_mul_of_pos_right (show |t x| < |t x|+1 by omega)
      (by positivity : 0 < (R:ℤ))).trans_le (mul_le_mul_of_nonneg_left step (by positivity))
  let B := (2:ℤ)^(16*m)
  let c i := (R:ℤ)*b i
  apply carry sp sz z (fun i => c i/B)
  intro x
  apply round_cap A x c (by unfold B; positivity)
  have eq : B * ((R:ℤ)*(t x - 2^m*z x)) - ∑ i, c i*A i x =
      (R:ℤ)*(B*(t x - 2^m*z x) - ∑ i, b i*A i x) := by
    simp only [c,mul_assoc,mul_sub,mul_sum,mul_left_comm B (R:ℤ)]
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℤ) < R),mul_comm]
  apply lt_of_le_of_lt _ (err x)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ha)

end
end Eto.Rows
