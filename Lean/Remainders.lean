import ModTest

/-! The same binary catalogue works simultaneously for every modulus in
a prescribed interval. Two small integer arrays suffice. -/
namespace Eto.Lift
open Finset
noncomputable section
variable {X W : Type} [Fintype W] {A : W → X → ℤ} {t v : X → ℤ} {R : ℤ} {l : ℕ}

def SmallMod (A : W → X → ℤ) (v : X → ℤ) (R : ℤ) : Prop :=
  (∀ x, |v x| ≤ ∑ i, |A i x|) ∧
    ∃ d : W → ℤ, ∀ x, R ∣ v x - ∑ i, d i*A i x

def TwoMod (A : W → X → ℤ) (t : X → ℤ) (m : ℕ) (R : ℤ) : Prop :=
  ∃ (v z : X → ℤ) (b : W → ℤ), SmallMod A v R ∧ SmallMod A z R ∧
    ∀ x, R*t x = v x + 2^m*z x + ∑ i, b i*A i x

theorem rounded (h : Near.Close A v l) (pos : 0 < R) (sz : R ≤ 2^l) :
    ∃ (E : X → ℤ) (d : W → ℤ), SmallMod A E R ∧ ∀ x, R*v x = E x + ∑ i, d i*A i x := by
  obtain ⟨f,_,hf⟩ := h
  let d (i : W) := ⌊(R:ℝ)*f i⌋
  let E (x : X) := R*v x - ∑ i, d i*A i x
  refine ⟨E,d,⟨?_,fun i => -d i,?_⟩,fun x => by simp [E]⟩
  · intro x
    have rp : 0 < (R:ℝ) := by exact_mod_cast pos
    have rl : (R:ℝ) ≤ 2^l := by exact_mod_cast sz
    have err : |(R:ℝ)*((v x:ℝ) - ∑ i, f i * (A i x:ℝ))| < 1 := by
      rw [abs_mul,abs_of_pos rp]
      exact (mul_lt_mul_of_pos_left (hf x) rp).trans_le
        (by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact rl)
    have frac : |∑ i, ((R:ℝ)*f i - d i) * (A i x:ℝ)| ≤ ∑ i, |(A i x:ℝ)| := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)
    have e : (E x:ℝ) = (R:ℝ)*((v x:ℝ) - ∑ i, f i * (A i x:ℝ)) +
        ∑ i, ((R:ℝ)*f i - d i) * (A i x:ℝ) := by
      simp only [E,Int.cast_sub,Int.cast_mul,Int.cast_sum,mul_sub,mul_sum,sub_mul,
        sum_sub_distrib,mul_assoc]
      ring
    have e' : |(E x:ℝ)| < 1 + ∑ i, |(A i x:ℝ)| := by
      rw [e]
      exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le err frac)
    have elt : |E x| < 1 + ∑ i, |A i x| := by exact_mod_cast e'
    omega
  · intro x
    refine ⟨v x,?_⟩
    simp [E,neg_mul,sum_neg_distrib]

theorem two_mod (sp : Near.Split A t l) :
    ∃ m : ℕ, ∀ R : ℤ, 0 < R → R ≤ 2^l → TwoMod A t m R := by
  obtain ⟨v,z,m,b,hv,hz,eq⟩ := sp
  refine ⟨m,?_⟩
  intro R pos sz
  obtain ⟨v',a,ha,ea⟩ := rounded hv pos sz
  obtain ⟨z',c,hc,ec⟩ := rounded hz pos sz
  refine ⟨v',z',fun i => a i + 2^m*c i + R*b i,ha,hc,?_⟩
  intro x
  rw [eq,mul_add,mul_add,mul_left_comm R (2^m),ea,ec]
  simp only [add_mul,mul_sum,mul_add,sum_add_distrib,mul_assoc]
  ring

end
end Eto.Lift
