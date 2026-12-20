import OneMod

/-! A rational integer divisible by an integer in the real algebraic integers is divisible in ℤ. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
abbrev O := ↥(integralClosure ℤ ℝ)

theorem descend {a b : ℤ} (h : (a:O) ∣ (b:O)) : a ∣ b := by
  obtain ⟨x,ex⟩ := h
  have e : (b:ℝ) = (a:ℝ)*(x:ℝ) := by
    simpa using congrArg ((integralClosure ℤ ℝ).val) ex
  by_cases ha : a = 0
  · rw [ha,Int.cast_zero,zero_mul] at e
    rw [show b = 0 by exact_mod_cast e]
    exact dvd_zero _
  let φ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have eq : φ ((b:ℚ)/a) = (x:ℝ) := by
    rw [map_div₀,map_intCast,map_intCast]
    exact (div_eq_iff (by exact_mod_cast ha : (a:ℝ) ≠ 0)).mpr (e.trans (mul_comm _ _))
  have int : IsIntegral ℤ ((b:ℚ)/a) := by
    rw [← isIntegral_algHom_iff φ φ.injective,eq]
    exact x.property
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  rw [eq_div_iff (by exact_mod_cast ha : (a:ℚ) ≠ 0),mul_comm] at hz
  refine ⟨z,?_⟩
  have e' : (a:ℚ) * (z:ℚ) = b := by simpa using hz
  exact_mod_cast e'.symm

variable {d m k : ℕ} {R : ℤ}

def Close (R : ℤ) (v y : ℝ) : Prop := ∃ z : O, v-y = R*(z:ℝ)

def blend (R : ℤ) (v : Fin d → ℤ) (z : Fin d → O) (S : Finset (Fin d)) : O :=
  ∏ i, if i ∈ S then R*z i else v i - R*z i

theorem expand (R : ℤ) (v : Fin d → ℤ) (z : Fin d → O) :
    ((∏ i, v i : ℤ) : O) = ∑ S ∈ (univ : Finset (Fin d)).powerset, blend R v z S := by
  have eq := prod_add (fun i => R*z i) (fun i => v i - R*z i) univ
  simp only [add_sub_cancel] at eq
  rw [Int.cast_prod,eq]
  refine sum_congr rfl fun S _ => ?_
  unfold blend
  rw [prod_ite]
  congr 2 <;> ext i <;> simp

theorem blend_dvd (R : ℤ) (v : Fin d → ℤ) (z : Fin d → O) (S : Finset (Fin d))
    (hs : m < S.card) : (R:O)^(m+1) ∣ blend R v z S := by
  unfold blend
  rw [prod_ite,prod_mul_distrib,prod_const]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  simpa using hs

theorem blend_cast (v : Fin d → ℤ) (z : Fin d → O) (y : Fin d → ℝ)
    (rel : ∀ i, (v i:ℝ)-y i = R*(z i:ℝ)) (S : Finset (Fin d)) :
    (blend R v z S : ℝ) = ∏ i, if i ∈ S then (v i : ℝ)-y i else y i := by
  change (integralClosure ℤ ℝ).val (blend R v z S) = _
  rw [blend,map_prod]
  refine prod_congr rfl fun i _ => ?_
  split <;> simp <;> linarith [rel i]

theorem weighted {G : Type} [Fintype G] (g : G → ℤ) (v : G → Fin d → ℤ) (y : G → Fin d → ℝ)
    (h : ∀ s i, Close R (v s i) (y s i))
    (kill : ∀ S : Finset (Fin d), S.card ≤ m → (∑ s, (g s : ℝ)*mix v y S s) = 0) :
    R^(m+1) ∣ (∑ s, g s * ∏ i, v s i) := by
  choose z hz using h
  have van (S : Finset (Fin d)) (hs : S.card ≤ m) :
      (∑ s, (g s : O) * blend R (v s) (z s) S) = 0 := by
    apply (show Function.Injective (integralClosure ℤ ℝ).val from Subtype.val_injective)
    simp only [map_sum,map_mul,map_intCast,map_zero]
    change (∑ s, (g s : ℝ) * (blend R (v s) (z s) S : ℝ)) = 0
    simp only [blend_cast _ _ _ (hz _)]
    exact kill S hs
  apply descend
  have eq (s) := expand R (v s) (z s)
  simp only [Int.cast_pow,Int.cast_sum,Int.cast_mul,eq,mul_sum]
  rw [sum_comm]
  refine dvd_sum fun S _ => ?_
  by_cases hs : S.card ≤ m
  · rw [van S hs]
    exact dvd_zero _
  exact dvd_sum fun s _ => dvd_mul_of_dvd_right (blend_dvd _ _ _ _ (lt_of_not_ge hs)) _

theorem truncate (v : Fin d → ℤ) (y : Fin d → ℝ)
    (rel : ∀ i, Close R (v i) (y i)) (h : ℕ) :
    Close (R^(h+1)) (∏ i, (v i:ℝ))
      (∑ S ∈ smallSets d h, ∏ i, if i ∈ S then (v i:ℝ) - y i else y i) := by
  choose z hz using rel
  let B := (univ : Finset (Fin d)).powerset
  let G := B.filter (fun S => ¬ S.card ≤ h)
  have eq : ((∏ i, v i : ℤ):O) = (∑ S ∈ smallSets d h, blend R v z S) +
        ∑ S ∈ G, blend R v z S := by
    rw [expand R v z]
    exact (sum_filter_add_sum_filter_not B _ _).symm
  have div : (R:O)^(h+1) ∣ (∑ S ∈ G, blend R v z S) :=
    dvd_sum fun S hs => blend_dvd _ _ _ _ (lt_of_not_ge (mem_filter.mp hs).2)
  obtain ⟨c,ec⟩ := div
  refine ⟨c,?_⟩
  rw [ec] at eq
  have g := congrArg ((integralClosure ℤ ℝ).val) eq
  simp only [map_add,map_mul,map_sum,map_pow,map_intCast,map_prod,Int.cast_prod] at g
  change (∏ i, (v i:ℝ)) = (∑ S ∈ smallSets d h, (blend R v z S:ℝ)) +
    (R:ℝ)^(h+1)*(c:ℝ) at g
  simp only [blend_cast _ _ _ hz] at g
  rw [g,add_sub_cancel_left,Int.cast_pow]

end
end Eto.Fibres
