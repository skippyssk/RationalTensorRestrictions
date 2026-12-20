/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualTopology

/-!
Identification of the full scaled spaces with their pointwise topologies.
The OpenAI coordinates record log base 2 and assign price zero to the
zero tensor. We recover its value separately, including at scale zero.
-/

open NumberField Real
namespace Tensor.Actual
open Arrays Scaling
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

local notation "Z" => (𝓞 ℚ)
local notation "ι" => (algebraMap Z ℚ)
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

abbrev Scales (P : Type) := {r : Obj ℚ P → ℝ // ModScale r}

/-- Agreement of a scaled log-price with a functional on every ordinary array. -/
def Matches (F : Functional Z P) (p : Obj ℚ P → ℝ) : Prop :=
  ∀ (I : P → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (x : (∀ i, I i) → ℚ), p (obj x) = logb 2 (evaluate F I x)

private theorem as_point (φ : ModularPoints P) :
    Paper.SpectralPoint (family φ.val.val) :=
  (point_iff _).mp ⟨φ.val.property,φ.property⟩

private theorem point_from {W : Family ℚ P} (h : Paper.SpectralPoint W) :
    ∃ φ : ModularPoints P, family φ.val.val = W :=
  let ⟨φ,e⟩ := (arrayEquiv P).surjective ⟨W,h⟩
  ⟨φ,congrArg Subtype.val e⟩

omit [Nonempty P] in
private theorem power_matches (φ : ModularPoints P) {F : Functional Z P} {a : ℝ}
    (ha : 0 < a) (e : IsPower F (family φ.val.val) a) :
    Matches F (fun x => a * logb 2 (φ.val x)) := by
  intro I _ _ x
  rw [e]
  change a * logb 2 (φ.val (obj x)) = logb 2 (φ.val (obj x) ^ a)
  rcases (φ.val.property.nonneg (obj x)).eq_or_lt with h|h
  · rw [← h, Real.zero_rpow ha.ne', logb_zero, mul_zero]
  · exact (logb_rpow_eq_mul_logb_of_pos h).symm

private theorem zero_matches (F : Functional Z P) (h : F.ghzRate (id : P → P) = 0) :
    Matches F (fun _ => 0) := by
  intro I _ _ x
  rw [evaluate_zero_scale F h]
  split <;> simp

theorem scale_exists (F : Functional Z P) : ∃ p : Scales P, Matches F p.val := by
  rcases (F.ghzRate_nonneg (id : P → P)).eq_or_lt with hz|ha
  · exact ⟨⟨_,Or.inl fun _ => rfl⟩, zero_matches F hz.symm⟩
  obtain ⟨W,⟨h,e⟩,_⟩ := Paper.unique_spectral_point F ha
  obtain ⟨φ,rfl⟩ := point_from h
  exact ⟨⟨_,Or.inr ⟨φ.val,φ.property,_,ha,fun _ => rfl⟩⟩, power_matches φ ha e⟩

theorem functional_exists (p : Scales P) : ∃ F : Functional Z P, Matches F p.val := by
  rcases p with ⟨p,hp | ⟨φ,hφ,a,ha,e⟩⟩
  · obtain ⟨F,hF,_⟩ := exists_unique_zero_scale (P := P)
    exact ⟨F, (funext hp).symm ▸ zero_matches F hF⟩
  · obtain ⟨F,⟨_,hF⟩,_⟩ := Paper.spectral_power (as_point ⟨φ,hφ⟩) ha
    exact ⟨F,(funext e).symm ▸ power_matches ⟨φ,hφ⟩ ha hF⟩


private theorem eval_cases (F : Functional Z P)
    (I : P → Type) [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)] (x : (∀ p,I p) → ℚ) :
    (x = 0 → evaluate F I x = 0) ∧ (x ≠ 0 → 0 < evaluate F I x) := by
  classical
  rcases (F.ghzRate_nonneg (id : P → P)).eq_or_lt with hz|ha
  · rw [evaluate_zero_scale F hz.symm]
    constructor <;> intro h <;> simp [h]
  obtain ⟨W,⟨h,e⟩,_⟩ := Paper.unique_spectral_point F ha
  obtain ⟨φ,rfl⟩ := point_from h
  rw [e]
  change (x = 0 → φ.val (obj x) ^ _ = 0) ∧ (x ≠ 0 → 0 < φ.val (obj x) ^ _)
  constructor
  · intro hx
    have ho : obj x = 0 := Raw.obj_zero.mpr hx
    rw [ho,φ.val.property.zero,zero_rpow ha.ne']
  · intro hx
    have ho : obj x ≠ 0 := Raw.obj_ne.mpr hx
    have h₁ : 1 ≤ φ.val (obj x) := φ.val.property.one ▸ φ.val.property.res (.one ho)
    exact Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) _

omit [Nonempty P] in
theorem scale_unique {F : Functional Z P} {p q : Scales P}
    (h : Matches F p.val) (g : Matches F q.val) : p = q := by
  apply Subtype.ext
  funext x
  obtain ⟨I,fi,ni,u,rfl⟩ := obj_surjective x
  exact (h I u).trans (g I u).symm

theorem functional_unique {p : Obj ℚ P → ℝ} {F G : Functional Z P}
    (h : Matches F p) (g : Matches G p) : F = G := by
  apply evaluate_injective
  funext I _ _ x
  by_cases hx : x = 0
  · rw [(eval_cases F I x).1 hx,(eval_cases G I x).1 hx]
  exact logb_injOn_pos (by norm_num : (1:ℝ)<2)
    ((eval_cases F I x).2 hx) ((eval_cases G I x).2 hx) ((h I x).symm.trans (g I x))

/-- Every scaled price, including the zero price, lifts uniquely to a functional. -/
theorem modScale_iff (p : Obj ℚ P → ℝ) :
    ModScale p ↔ ∃! F : Functional Z P, Matches F p := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := functional_exists (P := P) ⟨p,h⟩
    exact ⟨F,hF,fun G hG => functional_unique hG hF⟩
  · rintro ⟨F,h,_⟩
    obtain ⟨q,hq⟩ := scale_exists F
    have e : p = q.val := by
      funext x
      obtain ⟨I,fi,ni,u,rfl⟩ := obj_surjective x
      exact (h I u).trans (hq I u).symm
    exact e.symm ▸ q.property

def scaleEquiv (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    Functional Z P ≃ Scales P where
  toFun F := (scale_exists F).choose
  invFun p := (functional_exists (P := P) p).choose
  left_inv F := functional_unique
    (functional_exists (P := P) (scale_exists F).choose).choose_spec (scale_exists F).choose_spec
  right_inv p := scale_unique (scale_exists (functional_exists (P := P) p).choose).choose_spec
    (functional_exists (P := P) p).choose_spec

theorem scaleEquiv_spec (F : Functional Z P) :
    Matches F (scaleEquiv P F).val := (scale_exists F).choose_spec


def values (F : Functional Z P) : TensorClass Z P → ℝ := F

@[instance_reducible] def functionalTopology (P : Type) [Fintype P] :
    TopologicalSpace (Functional Z P) :=
  TopologicalSpace.induced (values (P := P)) inferInstance

attribute [local instance] functionalTopology

theorem continuous_scale : Continuous (scaleEquiv P) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  obtain ⟨I,fi,ni,u,rfl⟩ := obj_surjective x
  change Continuous (fun F => (scaleEquiv P F).val (obj u))
  simp only [fun F : Functional Z P => scaleEquiv_spec F I u]
  by_cases hu : u = 0
  · simp only [fun F => (eval_cases F I u).1 hu]
    exact continuous_const
  apply Continuous.logb _ (fun F => ((eval_cases F I u).2 hu).ne')
  obtain ⟨A,hA⟩ := has_model (tensor u)
  change Continuous (fun F : Functional Z P => extend F (tensor u))
  simp only [extend_eq _ hA]
  exact (continuous_apply A).comp (show Continuous (values (P := P)) from continuous_induced_dom)

theorem scaleEquiv_symm_apply (p : Scales P)
    (I : P → Type) [∀ i,Fintype (I i)] [∀ i,Nonempty (I i)]
    (x : (∀ i,I i) → ℚ) :
    evaluate ((scaleEquiv P).symm p) I x = if x = 0 then 0 else 2 ^ (p.val (obj x)) := by
  classical
  obtain ⟨F,rfl⟩ := (scaleEquiv P).surjective p
  rw [Equiv.symm_apply_apply]
  split
  · next h => exact (eval_cases F I x).1 h
  · next h =>
    rw [scaleEquiv_spec F I x, Real.rpow_logb (by norm_num) (by norm_num) ((eval_cases F I x).2 h)]

theorem continuous_scale_symm : Continuous (scaleEquiv P).symm := by
  classical
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro X
  let a := square (TensorClass.map ι X)
  let I := fun _ : P => Fin (a.n+1)
  have eq (p : Scales P) :
      values ((scaleEquiv P).symm p) X = evaluate ((scaleEquiv P).symm p) I a.entries :=
    ((eval_square (extend_mono ((scaleEquiv P).symm p)) (TensorClass.map ι X)).trans
      (extend_map _ _)).symm
  change Continuous (fun p => values ((scaleEquiv P).symm p) X)
  simp only [eq, scaleEquiv_symm_apply]
  by_cases hx : a.entries = 0
  · simp only [ite_eq_left hx]
    exact continuous_const
  simp only [ite_eq_right hx]
  exact continuous_const.rpow ((continuous_apply (obj a.entries)).comp continuous_subtype_val)
    (fun _ => Or.inl (by norm_num))

/-- The zero price belongs to the same pointwise topology as all positive scales. -/
def scaleHomeomorph (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    Functional Z P ≃ₜ Scales P :=
  ⟨scaleEquiv P,continuous_scale,continuous_scale_symm⟩

end
end Tensor.Actual
