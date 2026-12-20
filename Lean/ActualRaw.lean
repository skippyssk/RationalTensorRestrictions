/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualTopology

open NumberField
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

open OAI.NumberTheory.Transcendence.Tensor (Layout)

/-- On every finite native layout the homeomorphism evaluates the same
weights and the same coordinate partitions, even in the empty format. -/
theorem normalEquiv_raw (F : Paper.Normal P) {X : Type} [Fintype X]
    (L : Layout P X) (t : X → ℚ) :
    (normalEquiv P F).val (Raw.of L t).obj =
      Scaling.extend F.val (classOf L.setoid t) := by
  classical
  cases isEmpty_or_nonempty X
  · have h := IsSimulatedBy.and_of_injective (κ := L.setoid) (κ' := ⊤) (μ := t)
      (ν := fun _ : Unit => (0:ℚ)) (f := fun _ => ())
      (fun x => isEmptyElim x) (by simp) (fun x => isEmptyElim x)
      (fun _ x => isEmptyElim x)
    have hz : Scaling.extend F.val (classOf L.setoid t) = Scaling.extend F.val
        (TensorClass.scalar 0) :=
      le_antisymm (Scaling.extend_mono F.val h.1.classOf_le)
        (Scaling.extend_mono F.val h.2.classOf_le)
    rw [hz,(Bridge.rational_of_normalized F.val F.property).zero,
      Raw.obj_zero.mpr (Subsingleton.elim _ _)]
    exact (normalEquiv P F).val.property.zero
  · let _ : ∀ p, Fintype (L.Leg p) := fun p => Fintype.ofFinite _
    let u := t ∘ L.legEquiv.symm
    have eo : (Raw.of L t).obj = obj (I := L.Leg) u := by
      apply Raw.obj_eq.mpr
      exact .inl ⟨L.legEquiv,L.local_legEquiv,fun i =>
        congrArg t (L.legEquiv.symm_apply_apply i).symm⟩
    have et : classOf L.setoid t = Arrays.tensor (I := L.Leg) u := by
      refine classOf_congr L.legEquiv ?_ ?_
      · intro x
        exact congrArg t (L.legEquiv.symm_apply_apply x).symm
      · intro p x y
        exact L.coord_eq_iff p x y
    rw [eo,et]
    exact normalEquiv_apply F L.Leg u

/-- A simultaneous integral representation computes the native value
without taking any limits. -/
theorem normalEquiv_integral (F : Paper.Normal P) {X : Type} [Fintype X]
    (L : Layout P X) (t : X → 𝓞 ℚ) :
    (normalEquiv P F).val (Raw.of L ((algebraMap (𝓞 ℚ) ℚ) ∘ t)).obj =
      F.val (classOf L.setoid t) := by
  rw [normalEquiv_raw]
  exact Scaling.extend_map F.val (classOf L.setoid t)

end
end Tensor.Actual
