import FibreGap

/-! Clear a rational dependence with a denominator controlled by the support used. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
open Matrix
variable {X W B : Type} [Fintype X] [Fintype W] [Fintype B] {a d k : ℕ}

def rectangular (A : B → X → ℤ) : Matrix X B ℤ := Matrix.of fun x i => A i x
def vol (A : B → X → ℤ) : ℤ :=
  ((rectangular A)ᵀ * rectangular A).det

theorem vol_ne {A : B → X → ℤ} (ind : LinearIndependent ℚ (rat ∘ A)) : vol A ≠ 0 := by
  let G := (rectangular A).map (Int.castRingHom ℚ)
  have key : vol A ≠ 0 ↔ (Gᵀ * G).det ≠ 0 := by
    have eq : (Int.castRingHom ℚ) (vol A) = (Gᵀ * G).det := by
      rw [vol,RingHom.map_det]
      change (((rectangular A)ᵀ * rectangular A).map (Int.castRingHom ℚ)).det = _
      rw [Matrix.map_mul]
      rfl
    rw [← eq]
    simp
  rw [key,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    Matrix.mulVec_injective_iff_isUnit.symm]
  change Function.Injective (Gᵀ * G).mulVecLin
  rw [← LinearMap.ker_eq_bot,ker_mulVecLin_transpose_mul_self,LinearMap.ker_eq_bot]
  change Function.Injective G.mulVec
  rw [Matrix.mulVec_injective_iff]
  exact ind

theorem vol_bound (A : B → X → ℤ) (ac : Fintype.card B ≤ 2^a)
    (dc : Fintype.card X ≤ 2^d) (ha : ∀ i x, |A i x| ≤ 2^k) :
    |vol A| ≤ 2^((a+(d+(k+k)))*2^a) := by
  unfold vol
  refine det_bound (a := a) (k := d+(k+k)) _ ac ?_
  intro i j
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have term (x : X) :
      |(rectangular A)ᵀ i x * rectangular A x j| ≤ (2:ℤ)^(k+k) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul (ha i x) (ha j x) (abs_nonneg _) (by positivity)
  apply (sum_le_sum (fun x _ => term x)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,pow_add _ d]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast dc) (by positivity)

theorem vol_clear (A : B → X → ℤ) {v : X → ℤ} (h : rat v ∈ hull A) :
    ∃ z : B → ℤ, ∀ x, vol A * v x = ∑ i, z i * A i x := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  obtain ⟨n,hn,c,hc⟩ := Fibres.clear b
  let E := rectangular A
  let D := Eᵀ * E
  have eq : (n:ℤ) • v = E *ᵥ c := by
    funext x
    have e := congrFun hb x
    simp [Finset.sum_apply,rat] at e
    have f := congrArg ((n:ℚ) * ·) e.symm
    simp only [mul_sum,← mul_assoc,hc] at f
    simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,E,rectangular,of_apply]
    simp_rw [mul_comm (A _ x)]
    exact_mod_cast f
  let z := D.adjugate *ᵥ (Eᵀ *ᵥ v)
  have main : (n:ℤ) • z = D.det • c := by
    unfold z
    rw [← mulVec_smul,← mulVec_smul,eq,mulVec_mulVec c Eᵀ E]
    change D.adjugate *ᵥ (D *ᵥ c) = _
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have all : (n:ℤ) • (E *ᵥ z) = (n:ℤ) • (D.det • v) := by
    rw [← mulVec_smul,main,mulVec_smul,← eq,smul_comm]
  refine ⟨z,fun x => ?_⟩
  have he := congrFun all.symm x
  simp only [Pi.smul_apply,smul_eq_mul] at he
  have he' := mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0) he
  simpa only [vol,E,D,mulVec,dotProduct,rectangular,of_apply,mul_comm (A _ x)] using he'

def denomBits (a d k : ℕ) := (a+(d+(k+k)))*2^a

theorem fixed_clear (A : W → X → ℤ) {v : X → ℤ} (h : rat v ∈ hull A)
    (ac : Fintype.card W ≤ 2^a) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) :
    ∃ z : W → ℤ, ∀ x, (((2^denomBits a d k).factorial:ℕ):ℤ) * v x =
      ∑ i, z i * A i x := by
  obtain ⟨B,f,inj,eq,li⟩ := exists_linearIndependent' ℚ (rat ∘ A)
  let := Fintype.ofInjective f inj
  let L := A ∘ f
  have e : hull L = hull A := eq
  obtain ⟨b,hb⟩ := vol_clear L (v := v) (by rwa [e])
  have pos : 0 < (vol L).natAbs := Int.natAbs_pos.mpr (vol_ne li)
  have bound : (vol L).natAbs ≤ 2^denomBits a d k := by
    rw [← Int.ofNat_le,Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
    exact vol_bound L ((Fintype.card_le_of_injective _ inj).trans ac) dc (fun i => ha (f i))
  have dv : vol L ∣ (((2^denomBits a d k).factorial:ℕ):ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_factorial pos bound
  obtain ⟨w,hw⟩ := dv
  refine ⟨fun j => w * ∑ i, if f i = j then b i else 0,fun x => ?_⟩
  rw [hw,mul_comm (vol L),mul_assoc,hb]
  simp only [mul_assoc,← mul_sum,sum_mul,ite_mul,zero_mul]
  congr 1
  rw [sum_comm]
  simp [L]


end
end Eto.Rows
