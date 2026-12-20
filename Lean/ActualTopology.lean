/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualOrder

/-!
A homeomorphism between the normalized integral functionals with pointwise
convergence and the modular subspace of the released spectrum.
-/

open NumberField
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

abbrev ModularPoints (P : Type) [Fintype P] := {φ : Point ℚ P // φ.Modular}

theorem point_iff (f : Obj ℚ P → ℝ) :
    (IsPoint f ∧ ∀ x y, BelowMod x y → f x ≤ f y) ↔ Paper.SpectralPoint (family f) := by
  constructor
  · rintro ⟨hf,hm⟩
    apply spectral_of_point hf
    rintro I J _ _ _ _ x y ⟨_,h⟩
    exact hm _ _ (finite_block h)
  · intro h
    obtain ⟨g,⟨hg,e⟩,_⟩ := point_of_spectral h
    exact ⟨family_injective e ▸ hg,
      modular_of_spectral h (fun I J _ _ _ _ X Y => (integral_order I J X Y).mp)⟩

def arrayEquiv (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] : ModularPoints P ≃ Paper.Ordinary P :=
  Equiv.ofBijective (fun φ => ⟨family φ.val.val,(point_iff _).mp
    ⟨φ.val.property,φ.property⟩⟩) (by
    constructor
    · intro φ ψ e
      exact Subtype.ext (Subtype.ext (family_injective (congrArg Subtype.val e)))
    · intro W
      obtain ⟨f,⟨hf,e⟩,_⟩ := point_of_spectral W.property
      have hm := ((point_iff f).mpr (e.symm ▸ W.property)).2
      exact ⟨⟨⟨f,hf⟩,hm⟩,Subtype.ext e⟩)

attribute [local instance] Paper.normalTopology Paper.ordinaryTopology

omit [DecidableEq P] [Nonempty P] in
theorem continuous_obj (x : Obj ℚ P) :
    Continuous (fun φ : ModularPoints P => φ.val x) := by
  have h : Continuous (fun p : Point ℚ P => p.val) := by
    unfold Point
    exact continuous_subtype_val
  exact (continuous_apply x).comp (h.comp continuous_subtype_val)

def arrayHomeomorph (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] : ModularPoints P ≃ₜ Paper.Ordinary P where
  toEquiv := arrayEquiv P
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    rintro ⟨I,fi,ne,u⟩
    exact continuous_obj (obj u)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    obtain ⟨I,fi,ne,u,rfl⟩ := obj_surjective x
    let a : Paper.ArrayInput P := ⟨I,fi,ne,u⟩
    have eq (W : Paper.Ordinary P) :
        ((arrayEquiv P).symm W).val (obj u) = Paper.ordinaryValues W a :=
      congrArg (fun z => Paper.ordinaryValues z a) ((arrayEquiv P).apply_symm_apply W)
    change Continuous (fun W => ((arrayEquiv P).symm W).val (obj u))
    simp only [eq]
    exact Paper.continuous_ordinary a

def normalEquiv (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] : Paper.Normal P ≃ ModularPoints P :=
  (Paper.fullEquiv P).trans (arrayEquiv P).symm

def normalHomeomorph (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] : Paper.Normal P ≃ₜ ModularPoints P :=
  (Paper.spectrumHomeomorph P).trans (arrayHomeomorph P).symm

theorem normalEquiv_apply (F : Paper.Normal P)
    (I : P → Type) [∀ p,Fintype (I p)] [∀ p, Nonempty (I p)] (x : (∀ p,I p) → ℚ) :
    (normalEquiv P F).val (obj x) = Arrays.evaluate F.val I x :=
  congrArg (fun z : Paper.Ordinary P => z.val I x)
    ((arrayEquiv P).apply_symm_apply (Paper.fullEquiv P F))

theorem normalEquiv_family (F : Paper.Normal P) :
    family (normalEquiv P F).val.val = Arrays.evaluate F.val :=
  congrArg Subtype.val
    ((arrayEquiv P).apply_symm_apply (Paper.fullEquiv P F))

theorem normalEquiv_symm_apply (φ : ModularPoints P)
    (I : P → Type) [∀ p,Fintype (I p)] [∀ p, Nonempty (I p)] (x : (∀ p,I p) → ℚ) :
    Arrays.evaluate ((normalEquiv P).symm φ).val I x = φ.val (obj x) := by
  rw [← normalEquiv_apply, Equiv.apply_symm_apply]

theorem normalHomeomorph_toEquiv (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    (normalHomeomorph P).toEquiv = normalEquiv P := rfl

end
end Tensor.Actual
