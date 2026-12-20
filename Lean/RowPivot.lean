import RowSlope

/-! A square minor of the lift matrix gives a denominator independent of the ambient dimension. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
open Matrix
variable {X W B : Type} [Fintype X] [Fintype W] [Fintype B] {a d k : ℕ}

def pivot (A : B → X → ℤ) (f : B → X) : Matrix B B ℤ :=
  Matrix.of fun i j => A j (f i)

theorem pivot_exists {A : B → X → ℤ} (ind : LinearIndependent ℚ (rat ∘ A)) :
    ∃ f : B → X, (pivot A f).det ≠ 0 := by
  let F := (detRowAlternating : (B → ℤ) [⋀^B]→ₗ[ℤ] ℤ).toMultilinearMap
  let g : B → X → B → ℤ := fun i x => A i x • (fun j => A j x)
  have eq : vol A = F (fun i => ∑ x, g i x) := by
    change vol A = (Matrix.of fun i => ∑ x, g i x).det
    unfold vol
    congr 1
    ext i j
    simp [Matrix.mul_apply,rectangular,g,Finset.sum_apply]
  by_contra! bad
  apply vol_ne ind
  rw [eq, F.map_sum (α := fun _ => X) g]
  refine sum_eq_zero (fun f _ => ?_)
  have h : F (fun i j => A j (f i)) = 0 := bad f
  unfold g
  rw [F.map_smul_univ (fun i => A i (f i)) (fun i j => A j (f i)),h,smul_zero]

omit [Fintype X] in
theorem pivot_clear (A : B → X → ℤ) {v : X → ℤ} (f : B → X) (h : rat v ∈ hull A) :
    ∃ z : B → ℤ, ∀ x, (pivot A f).det * v x = ∑ i, z i * A i x := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  obtain ⟨n,hn,c,hc⟩ := Fibres.clear b
  let E := rectangular A
  let D := pivot A f
  have eq : (n:ℤ) • v = E *ᵥ c := by
    funext x
    have e := congrFun hb x
    simp [Finset.sum_apply,rat] at e
    have f := congrArg ((n:ℚ) * ·) e.symm
    simp only [mul_sum,← mul_assoc,hc] at f
    simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,E,rectangular,of_apply]
    simp_rw [mul_comm (A _ x)]
    exact_mod_cast f
  let z := D.adjugate *ᵥ (v ∘ f)
  have small : (n:ℤ) • (v ∘ f) = D *ᵥ c := by
    funext i
    exact congrFun eq (f i)
  have main : (n:ℤ) • z = D.det • c := by
    unfold z
    rw [← mulVec_smul,small,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have all : (n:ℤ) • (E *ᵥ z) = (n:ℤ) • (D.det • v) := by
    rw [← mulVec_smul,main,mulVec_smul,← eq,smul_comm]
  refine ⟨z,fun x => ?_⟩
  have he := congrFun all.symm x
  simp only [Pi.smul_apply,smul_eq_mul] at he
  have he' := mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0) he
  simpa only [E,D,mulVec,dotProduct,rectangular,of_apply,mul_comm (A _ x)] using he'

def smallBits (a k : ℕ) := (a+k)*2^a

theorem small_clear (A : W → X → ℤ) {v : X → ℤ} (h : rat v ∈ hull A)
    (ac : Fintype.card W ≤ 2^a)
    (ha : ∀ i x, |A i x| ≤ 2^k) :
    ∃ z : W → ℤ, ∀ x, (((2^smallBits a k).factorial:ℕ):ℤ) * v x =
      ∑ i, z i * A i x := by
  obtain ⟨B,f,inj,eq,li⟩ := exists_linearIndependent' ℚ (rat ∘ A)
  let := Fintype.ofInjective f inj
  let L := A ∘ f
  have e : hull L = hull A := eq
  obtain ⟨r,hr⟩ := pivot_exists (A := L) li
  obtain ⟨b,hb⟩ := pivot_clear L (v := v) r (by rwa [e])
  have pos : 0 < ((pivot L r).det).natAbs := Int.natAbs_pos.mpr hr
  have bound : ((pivot L r).det).natAbs ≤ 2^smallBits a k := by
    rw [← Int.ofNat_le,Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]
    exact det_bound (pivot L r) ((Fintype.card_le_of_injective _ inj).trans ac)
      (fun i j => ha (f j) (r i))
  have dv : (pivot L r).det ∣ (((2^smallBits a k).factorial:ℕ):ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using Nat.dvd_factorial pos bound
  obtain ⟨w,hw⟩ := dv
  refine ⟨fun j => w * ∑ i, if f i = j then b i else 0,fun x => ?_⟩
  rw [hw,mul_comm ((pivot L r).det),mul_assoc,hb]
  simp only [mul_assoc,← mul_sum,sum_mul,ite_mul,zero_mul]
  congr 1
  rw [sum_comm]
  simp [L]


end
end Eto.Rows
