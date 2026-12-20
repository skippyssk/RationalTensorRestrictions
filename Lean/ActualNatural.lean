/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualScale

open NumberField Real
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

open OAI.NumberTheory.Transcendence.Tensor (Layout)

/-- On every finite native layout the scaled log-price evaluates the same
weights and the same coordinate partitions, even in the empty format. -/
theorem scaleEquiv_raw (F : Functional (𝓞 ℚ) P) {X : Type} [Fintype X]
    (L : Layout P X) (t : X → ℚ) :
    (scaleEquiv P F).val (Raw.of L t).obj =
      logb 2 (Scaling.extend F (classOf L.setoid t)) := by
  classical
  cases isEmpty_or_nonempty X
  · have h := IsSimulatedBy.and_of_injective (κ := L.setoid) (κ' := ⊤) (μ := t)
      (ν := fun _ : Unit => (0:ℚ)) (f := fun _ => ())
      (fun x => isEmptyElim x) (by simp) (fun x => isEmptyElim x)
      (fun _ x => isEmptyElim x)
    have hz : Scaling.extend F (classOf L.setoid t) = Scaling.extend F
        (TensorClass.scalar 0) :=
      le_antisymm (Scaling.extend_mono F h.1.classOf_le)
        (Scaling.extend_mono F h.2.classOf_le)
    rw [hz,Raw.obj_zero.mpr (Subsingleton.elim _ _),← obj_zero]
    have eq := scaleEquiv_spec F (fun _ => Unit) (fun _ => 0)
    unfold Arrays.evaluate at eq
    rw [Arrays.singleton_tensor] at eq
    exact eq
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
    exact scaleEquiv_spec F L.Leg u

/-- A simultaneous integral representation computes the native value
without taking any limits. -/
theorem scaleEquiv_integral (F : Functional (𝓞 ℚ) P) {X : Type} [Fintype X]
    (L : Layout P X) (t : X → 𝓞 ℚ) :
    (scaleEquiv P F).val (Raw.of L ((algebraMap (𝓞 ℚ) ℚ) ∘ t)).obj =
      logb 2 (F (classOf L.setoid t)) := by
  rw [scaleEquiv_raw]
  exact congrArg (logb 2) (Scaling.extend_map F (classOf L.setoid t))


variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] [Nonempty P] [Nonempty Q] in
theorem extend_comap (F : Functional (𝓞 ℚ) P) (f : Q → P) (X : TensorClass ℚ Q) :
    Scaling.extend (F.comap f) X = Scaling.extend F (TensorClass.push f X) := by
  have h : (Scaling.extend F).compAddMonoidHom (TensorClass.push f) =
      Scaling.extend (F.comap f) := by
    apply Scaling.extend_unique
    intro A
    change Scaling.extend F (TensorClass.push f _) = F (TensorClass.push f A)
    rw [← TensorClass.map_push,Scaling.extend_map]
  rw [← h]
  rfl

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] [Nonempty P] [Nonempty Q] in
theorem map_setoid {X : Type} (L : Layout Q X) (f : Q → P) :
    (L.map f).setoid = Partitions.push L.setoid f := by
  apply Partitions.ext
  intro p x y
  rw [Partitions.push_apply]
  rfl

/-- The full scaled comparison commutes with arbitrary finite-site maps.
This includes merging legs, relabelling and adjoining trivial sites. -/
theorem scaleEquiv_natural (F : Functional (𝓞 ℚ) P) (f : Q → P) (x : Obj ℚ Q) :
    (scaleEquiv Q (F.comap f)).val x = (scaleEquiv P F).val (Obj.map f x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let _ := Fintype.ofFinite r.X
  rw [← Raw.map_obj]
  change (scaleEquiv Q (F.comap f)).val (Raw.of r.lay r.val).obj =
    (scaleEquiv P F).val (Raw.of (r.lay.map f) r.val).obj
  rw [scaleEquiv_raw,scaleEquiv_raw,extend_comap,TensorClass.push_classOf_eq,map_setoid]

end
end Tensor.Actual
