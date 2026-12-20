import SignedCriterion

/-! # An integral decomposition with two points close to the same real span -/

open Filter Finset
namespace Eto.Near

variable {D W : Type} [Fintype W]

/-- A bounded real combination of the columns of A, close to an integral vector.
The coefficients can depend on the vector but are shared by all coordinates. -/
def Close (A : W → D → ℤ) (v : D → ℤ) (a : ℕ) : Prop :=
  ∃ f : W → ℝ, (∀ i, |f i| ≤ 1) ∧
    ∀ j, |(v j : ℝ) - ∑ i, f i * (A i j : ℝ)| < ((2:ℝ)^a)⁻¹

/-- Exact reconstruction. No bounds are required on the final integral coefficients. -/
def Split (A : W → D → ℤ) (t : D → ℤ) (a : ℕ) : Prop :=
  ∃ (v z : D → ℤ) (m : ℕ) (b : W → ℤ),
    Close A v a ∧ Close A z a ∧
    ∀ j, t j = v j + 2^m * z j + ∑ i, b i * A i j

variable {A : W → D → ℤ} {v t : D → ℤ} {a : ℕ}

theorem Close.bound (h : Close A v a) (j : D) :
    |v j| ≤ ∑ i, |A i j| := by
  obtain ⟨f,hf,err⟩ := h
  have e : |(v j : ℝ) - ∑ i, f i * (A i j : ℝ)| < 1 :=
    (err j).trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have b : |∑ i, f i * (A i j : ℝ)| ≤ ∑ i, |(A i j : ℝ)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf i)
  have z : |(v j : ℝ)| < (∑ i, |(A i j : ℝ)|) + 1 := by
    have h1 := abs_sub_le (v j : ℝ) (∑ i, f i * (A i j : ℝ)) 0
    rw [sub_zero, sub_zero] at h1
    linarith
  have k : |v j| < (∑ i, |A i j|) + 1 := by exact_mod_cast z
  omega

theorem split_of_modular {m : ℕ} {z : D → ℤ} {d : W → ℝ}
    (ha : a ≤ m) (hb : ∀ i, |d i| ≤ 2^m)
    (ht : ∀ j, (|(t j : ℝ)| + 1) * 2^a ≤ 2^m)
    (he : ∀ j, |(t j : ℝ) - ∑ i, d i * (A i j : ℝ) - (2:ℝ)^m * z j| <
      ((2:ℝ)^m)⁻¹) : Split A t a := by
  let b (i : W) := ⌊d i⌋
  let w (j : D) := t j - 2^m * z j - ∑ i, b i * A i j
  have hp : 0 < (2:ℝ)^m := by positivity
  refine ⟨w,z,m,b,⟨fun i => d i - b i,?_,?_⟩,⟨fun i => -(d i) / 2^m,?_,?_⟩,?_⟩
  · intro i
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le
  · intro j
    simp only [w,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,Int.cast_sum,
      sub_mul,sum_sub_distrib]
    rw [show ∀ x y z c : ℝ, x - c - y - (z - y) = x - z - c by intros; ring]
    exact (he j).trans_le (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ha))
  · intro i
    rw [abs_div, abs_neg, abs_of_pos hp, div_le_one hp]
    exact hb i
  · intro j
    simp only [div_mul_eq_mul_div,← Finset.sum_div, neg_mul, Finset.sum_neg_distrib]
    rw [neg_div, sub_neg_eq_add, ← mul_div_cancel_right₀ (z j : ℝ) hp.ne', ← add_div,
      abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    have h1 := (he j).trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have h2 := (le_div_iff₀ (show 0 < (2:ℝ)^a by positivity)).mpr (ht j)
    rw [div_eq_mul_inv, mul_comm] at h2
    refine lt_of_lt_of_le ?_ h2
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [le_abs_self (t j : ℝ), neg_le_abs (t j : ℝ)]
  · intro j
    simp only [w]
    ring

variable [Fintype D]

theorem split_of_short {m : ℕ} (hm : 1 ≤ m) (ha : a ≤ m)
    (dim : Fintype.card D ≤ 2^m) (terms : Fintype.card W ≤ 2^m)
    (entries : ∀ i j, |A i j| ≤ 2^m)
    (ht : ∀ j, (|t j| + 1) * 2^a ≤ 2^m)
    (test : ∀ e : D → ℤ, (∀ j, |e j| ≤ 2^(13*m)) →
      (∀ i, ∑ j, e j * A i j = 0) → ∑ j, e j * t j = 0) :
    Split A t a := by
  obtain ⟨b,z,hb,err⟩ := Tensor.Fourier.dyadic A t m hm dim terms entries (by
    intro e hsum
    apply test e
    intro j
    exact (single_le_sum (f := fun j => |e j|) (fun _ _ => abs_nonneg _)
      (mem_univ j)).trans hsum)
  apply split_of_modular (d := fun i => (b i : ℝ) / 2^(16*m)) (z := z) ha
  · intro i
    rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(16*m)), div_le_iff₀ (by positivity),
      ← pow_add, show m + 16*m = 17*m by omega]
    exact_mod_cast (hb i).le
  · intro j
    exact_mod_cast ht j
  · intro j
    have e : |(2:ℝ)^(16*m) * ((t j : ℝ) - (2:ℝ)^m * z j) -
        ∑ i, (b i : ℝ) * A i j| * 2^m < 2^(16*m) := by exact_mod_cast err j
    have eq : (t j : ℝ) - (∑ i, (b i : ℝ) / 2^(16*m) * (A i j : ℝ)) -
        (2:ℝ)^m * (z j : ℝ) =
        ((2:ℝ)^(16*m) * ((t j : ℝ) - (2:ℝ)^m * z j) -
          ∑ i, (b i : ℝ) * A i j) / 2^(16*m) := by
      simp only [div_mul_eq_mul_div,← Finset.sum_div]
      field_simp
      ring
    rw [eq,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(16*m)),← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact e

private theorem dot_combination {R : Type} [CommRing R] (e : D → R)
    (X : W → D → R) (b : W → R) (h : ∀ i, ∑ j, e j * X i j = 0) :
    ∑ j, e j * ∑ i, b i * X i j = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp only [mul_left_comm (e _) (b i),← mul_sum,h,mul_zero]

theorem Close.annihilate (h : Close A v a) (e : D → ℤ)
    (hs : ∑ j, |e j| < 2^a) (h0 : ∀ i, ∑ j, e j * A i j = 0) :
    ∑ j, e j * v j = 0 := by
  obtain ⟨f,_,err⟩ := h
  have zero := dot_combination (fun j => (e j : ℝ)) (fun i j => (A i j : ℝ)) f
    (fun i => by exact_mod_cast h0 i)
  have hz : |∑ j, (e j : ℝ) * (v j : ℝ)| < 1 := by
    rw [← sub_zero (∑ j, (e j : ℝ) * (v j : ℝ)),← zero,← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    calc
      _ ≤ ∑ j, |(e j : ℝ)| * ((2:ℝ)^a)⁻¹ := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (err j).le (abs_nonneg _)
      _ < 1 := by
        rw [← sum_mul,← div_eq_mul_inv,div_lt_one (by positivity)]
        exact_mod_cast hs
  apply Int.abs_lt_one_iff.mp
  exact_mod_cast hz

theorem Split.annihilate (h : Split A t a) (e : D → ℤ)
    (hs : ∑ j, |e j| < 2^a) (h0 : ∀ i, ∑ j, e j * A i j = 0) :
    ∑ j, e j * t j = 0 := by
  obtain ⟨v,z,m,b,hv,hz,ht⟩ := h
  simp_rw [ht,mul_add,sum_add_distrib]
  rw [hv.annihilate e hs h0, dot_combination e A b h0]
  simp only [mul_left_comm (e _) ((2:ℤ)^m),← mul_sum,hz.annihilate e hs h0, mul_zero,add_zero]

end Eto.Near
