import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bounded integral coordinates for descent to the rationals

For an integral basis B, any diagonal entry of the multiplication matrix
of x gives a rational linear functional of x. It takes the value 1 at 1
and has integer values on algebraic integers. Trace duality controls
both these entries and ordinary basis coordinates at all embeddings.
-/

namespace Eto.Field

open NumberField Module
noncomputable section
variable {K : Type} [Field K] [NumberField K]

private def weight (v : K) : ℝ := ∑ σ : K →ₐ[ℚ] ℂ, ‖σ v‖

private theorem weight_nonneg (v : K) : 0 ≤ weight v :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem trace_bound (v x : K) (M : ℝ) (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ M) :
    |(Algebra.trace ℚ K (x * v) : ℝ)| ≤ weight v * M := by
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings,
    weight, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun σ _ => ?_
  rw [map_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h σ.toRingHom) (norm_nonneg _)

private theorem repr_trace {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Basis ι ℚ K) (x : K) (i : ι) :
    B.repr x i = Algebra.trace ℚ K (x * B.traceDual i) := by
  have h := B.traceDual.traceDual_repr_apply x i
  rwa [Basis.traceDual_traceDual, Algebra.traceForm_apply] at h

/-- One integral basis and a projection fixing 1, with one uniform
constant controlling all errors after passing to rational coordinates. -/
theorem coordinates (K : Type) [Field K] [NumberField K] :
    ∃ (ι : Type) (_ : Fintype ι) (B : Module.Basis ι ℚ K) (π : K →ₗ[ℚ] ℚ) (C : ℝ),
      1 ≤ C ∧ (∀ i, IsIntegral ℤ (B i)) ∧
      (∀ x : K, IsIntegral ℤ x → ∀ i, ∃ z : ℤ, B.repr x i = z) ∧
      (∀ x : K, ∀ M : ℝ, 0 ≤ M → (∀ σ : K →+* ℂ, ‖σ x‖ ≤ M) →
        ∀ i, |(B.repr x i : ℝ)| ≤ C*M) ∧
      π 1 = 1 ∧
      (∀ x : K, IsIntegral ℤ x → ∃ z : ℤ, π x = z) ∧
      (∀ x : K, ∀ M : ℝ, 0 ≤ M → (∀ σ : K →+* ℂ, ‖σ x‖ ≤ M) →
        |(π x : ℝ)| ≤ C*M) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let B : Basis ι ℚ K := integralBasis K
  obtain ⟨j⟩ := B.index_nonempty
  let π := (B.coord j).comp (LinearMap.mulRight ℚ (B j))
  have act (x : K) : π x = B.repr (x * B j) j := rfl
  have hb (i : ι) : IsIntegral ℤ (B i) := by
    rw [show B = integralBasis K from rfl, integralBasis_apply]
    exact RingOfIntegers.isIntegral_coe _
  have hz (x : K) (hx : IsIntegral ℤ x) (i : ι) : ∃ z : ℤ, B.repr x i = z := by
    let a : 𝓞 K := ⟨x,hx⟩
    refine ⟨(RingOfIntegers.basis K).repr a i, ?_⟩
    exact integralBasis_repr_apply K a i
  let A := ∑ i, weight (B.traceDual i)
  let D := weight (B j * B.traceDual j)
  let C := 1 + A + D
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => weight_nonneg _
  have hd : 0 ≤ D := weight_nonneg _
  refine ⟨ι, inferInstance, B, π, C, by unfold C; linarith, hb, hz, ?_, ?_, ?_, ?_⟩
  · intro x M hM h i
    rw [repr_trace]
    have hi : weight (B.traceDual i) ≤ A :=
      Finset.single_le_sum (f := fun k => weight (B.traceDual k))
        (fun _ _ => weight_nonneg _) (Finset.mem_univ i)
    exact (trace_bound _ x M h).trans
      (mul_le_mul_of_nonneg_right (hi.trans (by unfold C; linarith)) hM)
  · rw [act, one_mul, Basis.repr_self, Finsupp.single_eq_same]
  · intro x hx
    exact hz (x * B j) (hx.mul (hb j)) j
  · intro x M hM h
    rw [act, repr_trace, mul_assoc]
    exact (trace_bound _ x M h).trans
      (mul_le_mul_of_nonneg_right (show D ≤ C by unfold C; linarith) hM)

end
end Eto.Field
