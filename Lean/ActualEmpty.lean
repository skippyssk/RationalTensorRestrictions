/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualNatural

/-!
The empty site set. Coalescing samples reduces the functional to its value
on the sum of their weights. There is only one scaled log-price, the zero
function, since there is no normalized spectral point on the empty set.
-/

open NumberField Finset
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Tensor (Layout)
noncomputable section
local notation "Z" => (𝓞 ℚ)

variable {P : Type} [IsEmpty P]

open Classical in
theorem empty_value (F : Functional Z P) {X : Type} [Fintype X]
    (κ : Partitions P X) [κ.HasFiniteSupport] (t : X → Z) :
    F (classOf κ t) = if ∑ x,t x = 0 then 0 else 1 := by
  classical
  have h : F (classOf κ t) = F (TensorClass.scalar (∑ x,t x)) := by
    refine Arrays.monotone_coalesce F.isAsympMonotone.monotone (fun _ => ()) ?_ ?_
    · rintro ⟨⟩
      simp
    · intro p
      exact isEmptyElim p
  rw [h]
  split
  · next hz =>
    rw [hz]
    exact le_antisymm (by simpa using F.apply_scalar_le 0) (F.nonneg _)
  · next hn => exact Scaling.apply_scalar F hn

theorem empty_functional_eq (F G : Functional Z P) : F = G := by
  refine DFunLike.ext _ _ fun X => ?_
  obtain ⟨T,rfl⟩ := X.exists_classOf_eq
  rw [empty_value,empty_value]

theorem empty_functional_unique (P : Type) [IsEmpty P] :
    ∃! _ : Functional Z P, True := by
  obtain ⟨F,_,_⟩ := Arrays.exists_unique_zero_scale (P := Unit)
  exact ⟨F.comap (fun _ => ()),trivial,fun G _ => empty_functional_eq _ _⟩

/-- With no site at which to distinguish blocks, two copies of the unit
would have both value two and value at most one. -/
theorem empty_no_point (φ : Point ℚ P) : False := by
  let L := Layout.subsingle P Unit
  let t (_ : Bool) (_ : Unit) : ℚ := 1
  have h := φ.property.direct L t (fun p => isEmptyElim p)
  have h1 (b : Bool) : φ (Raw.of L (t b)).obj = 1 := φ.property.one
  have pure : L.Pure (∑ b,t b) :=
    (L.pure_const ((∑ b,t b) ())).congr (fun x => by cases x; rfl)
  have le := φ.property.res (Obj.Res.pure (r := Raw.of L (∑ b,t b))
    (one_ne_zero : (1 : Obj ℚ P) ≠ 0) pure)
  rw [h,φ.property.one] at le
  norm_num [h1] at le

theorem empty_rates_iff (p : Obj ℚ P → ℝ) : IsModRates p ↔ p = 0 := by
  constructor
  · intro h
    rcases h ∅ with h|⟨φ,_⟩
    · let f : P → (∅ : Finset P) := fun x => isEmptyElim x
      funext x
      have e := h (Obj.map f x)
      dsimp only at e
      rw [Obj.map_map,show (Subtype.val : (∅ : Finset P) → P) ∘ f = id from
        funext fun x => isEmptyElim x, Obj.map_id] at e
      exact e
    · exact (empty_no_point φ).elim
  · rintro rfl s
    exact .inl fun _ => rfl

theorem empty_rates_unique (P : Type) [IsEmpty P] :
    ∃! p : Obj ℚ P → ℝ, IsModRates p :=
  ⟨0,(empty_rates_iff _).mpr rfl,fun p h => (empty_rates_iff p).mp h⟩

def emptyEquiv (P : Type) [IsEmpty P] :
    Functional Z P ≃ {p : Obj ℚ P → ℝ // IsModRates p} where
  toFun _ := ⟨0,(empty_rates_iff _).mpr rfl⟩
  invFun _ := (empty_functional_unique P).exists.choose
  left_inv _ := empty_functional_eq _ _
  right_inv p := Subtype.ext ((empty_rates_iff p.val).mp p.property).symm

end
end Tensor.Actual
