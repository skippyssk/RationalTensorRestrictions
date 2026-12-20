/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualGlobal
import ActualGluing

/-!
On arbitrary nonempty sets of sites, global functionals are homeomorphic
to OpenAI's modular systems. A finite test is allowed to identify sites.
-/
open NumberField
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section
local notation "Z" => (𝓞 ℚ)
variable {P : Type} [Nonempty P]

abbrev Systems (P : Type) := {p : Obj ℚ P → ℝ // IsModRates p}

theorem system_iff (p : Obj ℚ P → ℝ) :
    IsModRates p ↔ ∃! F : Functional Z P, Compatible F p :=
  ⟨glue_functional p, fun ⟨_,h,_⟩ => compatible_rates h⟩

theorem unique_system (F : Functional Z P) : ∃! p : Systems P, Compatible F p.val := by
  obtain ⟨p,h⟩ := compatible_exists F
  exact ⟨⟨p,compatible_rates h⟩,h,fun _ g => Subtype.ext (price_unique g h)⟩

def systemEquiv (P : Type) [Nonempty P] :
    Functional Z P ≃ Systems P where
  toFun F := (unique_system F).exists.choose
  invFun p := ((system_iff _).mp p.property).exists.choose
  left_inv F := ((system_iff _).mp (unique_system F).exists.choose.property).unique
    ((system_iff _).mp (unique_system F).exists.choose.property).exists.choose_spec
    (unique_system F).exists.choose_spec
  right_inv p := (unique_system ((system_iff _).mp p.property).exists.choose).unique
    (unique_system ((system_iff _).mp p.property).exists.choose).exists.choose_spec
    ((system_iff _).mp p.property).exists.choose_spec

theorem systemEquiv_spec (F : Functional Z P) :
    Compatible F (systemEquiv P F).val := (unique_system F).exists.choose_spec

theorem systemEquiv_natural {T : Type} [Nonempty T] (F : Functional Z P)
    (f : T → P) (x : Obj ℚ T) :
    (systemEquiv T (F.comap f)).val x = (systemEquiv P F).val (Obj.map f x) := by
  classical
  obtain ⟨Q,fi,ne,g,y,rfl⟩ := finite_rep x
  rw [Obj.map_map,← systemEquiv_spec _ g,← systemEquiv_spec _ (f ∘ g),Functional.comap_comap]

theorem finite_agreement [Fintype P] [DecidableEq P] (F : Functional Z P) :
    (systemEquiv P F).val = (scaleEquiv P F).val := by
  funext x
  simpa only [Functional.comap_id,Obj.map_id] using (systemEquiv_spec F id x).symm

@[instance_reducible] def siteTopology (P : Type) :
    TopologicalSpace (Functional Z P) :=
  TopologicalSpace.induced (fun F : Functional Z P => (F : TensorClass Z P → ℝ)) inferInstance

attribute [local instance] siteTopology

omit [Nonempty P] in
private theorem cont_eval (X : TensorClass Z P) :
    Continuous (fun F : Functional Z P => F X) :=
  (continuous_apply X).comp (show Continuous (fun F : Functional Z P =>
    (F : TensorClass Z P → ℝ)) from continuous_induced_dom)

theorem continuous_system : Continuous (systemEquiv P) := by
  classical
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  obtain ⟨Q,fi,ne,f,y,rfl⟩ := finite_rep x
  change Continuous (fun F => (systemEquiv P F).val (Obj.map f y))
  simp only [fun F => (systemEquiv_spec F f y).symm]
  have hc : Continuous (fun F : Functional Z P => F.comap f) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro Y
    exact cont_eval (TensorClass.push f Y)
  exact (continuous_apply y).comp (continuous_subtype_val.comp (continuous_scale.comp hc))

theorem continuous_system_symm : Continuous (systemEquiv P).symm := by
  classical
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro X
  obtain ⟨s,ne,Y,rfl⟩ := exists_finite_push X
  let i : s → P := Subtype.val
  let r : Systems P → Scales s := fun p => ⟨fun y => p.val (Obj.map i y),p.property s⟩
  have hr : Continuous r := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    exact (continuous_apply (Obj.map i x)).comp continuous_subtype_val
  have eq (p : Systems P) :
      ((systemEquiv P).symm p).comap i = (scaleEquiv s).symm (r p) := by
    apply (scaleEquiv s).injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨F,rfl⟩ := (systemEquiv P).surjective p
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext (funext (systemEquiv_spec F i))
  change Continuous (fun p => ((systemEquiv P).symm p).comap i Y)
  simp only [eq]
  exact (cont_eval Y).comp (continuous_scale_symm.comp hr)

/-- No finiteness assumption on the ambient set of sites. -/
def systemHomeomorph (P : Type) [Nonempty P] : Functional Z P ≃ₜ Systems P :=
  ⟨systemEquiv P,continuous_system,continuous_system_symm⟩

end
end Tensor.Actual
