/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualNatural

/-!
Restriction and reconstruction of scaled prices from all nonempty finite
systems of sites. Objects of the OpenAI repository have finite support.
-/

open NumberField
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section
local notation "Z" => (𝓞 ℚ)
variable {P : Type} [Nonempty P]

def Compatible (F : Functional Z P) (p : Obj ℚ P → ℝ) : Prop :=
  ∀ {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] (f : Q → P) (x : Obj ℚ Q),
    (scaleEquiv Q (F.comap f)).val x = p (Obj.map f x)

theorem finite_rep (x : Obj ℚ P) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (f : Q → P)
      (y : Obj ℚ Q), Obj.map f y = x := by
  classical
  let p := Classical.arbitrary P
  let s := insert p x.finite_supp.toFinset
  let q : s := ⟨p,Finset.mem_insert_self _ _⟩
  let f : P → s := fun i => if h : i ∈ s then ⟨i,h⟩ else q
  refine ⟨s,inferInstance,⟨q⟩,Subtype.val,Obj.map f x,?_⟩
  rw [Obj.map_map]
  refine (Obj.map_congr (g := id) ?_).trans (Obj.map_id x)
  intro i hi
  have hs : i ∈ s := Finset.mem_insert_of_mem (by simpa using hi)
  simp [f,hs]

omit [Nonempty P] in
private theorem same_rep (F : Functional Z P) {Q R : Type}
    [Fintype Q] [Nonempty Q] [DecidableEq Q] [Fintype R] [Nonempty R] [DecidableEq R]
    (f : Q → P) (g : R → P) (x : Obj ℚ Q) (y : Obj ℚ R)
    (h : Obj.map f x = Obj.map g y) :
    (scaleEquiv Q (F.comap f)).val x = (scaleEquiv R (F.comap g)).val y := by
  classical
  let s := Finset.univ.image f ∪ Finset.univ.image g
  let u : Q → s := fun i => ⟨f i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let v : R → s := fun j => ⟨g j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  let : Nonempty s := ⟨u (Classical.arbitrary Q)⟩
  let i : s → P := Subtype.val
  obtain ⟨r,hr⟩ := (show Function.Injective i from Subtype.val_injective).hasLeftInverse
  have eq : Obj.map u x = Obj.map v y := by
    have e := congrArg (Obj.map r) h
    rw [Obj.map_map,Obj.map_map,show r ∘ f = u from funext fun a => hr (u a),
      show r ∘ g = v from funext fun a => hr (v a)] at e
    exact e
  have e₁ := scaleEquiv_natural (F.comap i) u x
  have e₂ := scaleEquiv_natural (F.comap i) v y
  rw [Functional.comap_comap,eq] at e₁
  rw [Functional.comap_comap] at e₂
  exact e₁.trans e₂.symm

theorem compatible_exists (F : Functional Z P) : ∃ p : Obj ℚ P → ℝ, Compatible F p := by
  classical
  choose Q fi ne f y h using finite_rep (P := P)
  let : ∀ x, Fintype (Q x) := fi
  let : ∀ x, Nonempty (Q x) := ne
  refine ⟨fun x => (scaleEquiv (Q x) (F.comap (f x))).val (y x),?_⟩
  intro R _ _ _ g z
  exact same_rep F g _ z _ (h _).symm

theorem price_unique {F : Functional Z P} {p q : Obj ℚ P → ℝ}
    (h : Compatible F p) (k : Compatible F q) : p = q := by
  classical
  funext x
  obtain ⟨Q,fi,ne,f,y,rfl⟩ := finite_rep x
  exact (h f y).symm.trans (k f y)


private theorem one_site_zero (p : Obj ℚ Unit → ℝ) (h : ModScale p) (x : Obj ℚ Unit) :
    p x = 0 := by
  rcases h with h|⟨φ,_,a,_,h⟩
  · exact h x
  rw [h]
  by_cases hx : x = 0
  · simp [hx,φ.property.zero]
  have h₁ : (1 : Obj ℚ Unit).Res x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    apply Obj.Res.pure one_ne_zero
    apply OAI.NumberTheory.Transcendence.Tensor.Layout.At.pure (s := ())
    intro i j e
    exact congrArg r.val (r.lay.separate fun s => by cases s; exact e)
  have eq : φ x = 1 := (le_antisymm (φ.property.res h₁) (φ.property.res (.one hx))).trans
    φ.property.one
  simp [eq]

theorem compatible_rates {F : Functional Z P} {p : Obj ℚ P → ℝ}
    (h : Compatible F p) : IsModRates p := by
  classical
  intro s
  cases isEmpty_or_nonempty s
  · left
    intro x
    let f : Unit → P := fun _ => Classical.arbitrary P
    let g : s → Unit := fun _ => ()
    have eq : (Subtype.val : s → P) = f ∘ g := funext fun i => isEmptyElim i
    change p (Obj.map (Subtype.val : s → P) x) = 0
    rw [eq,← Obj.map_map,← h f]
    exact one_site_zero _ (scaleEquiv Unit (F.comap f)).property _
  · have e : (scaleEquiv s (F.comap Subtype.val)).val =
        fun x => p (Obj.map (Subtype.val : s → P) x) := funext (h _)
    rw [← e]
    exact (scaleEquiv s (F.comap Subtype.val)).property

end
end Tensor.Actual
