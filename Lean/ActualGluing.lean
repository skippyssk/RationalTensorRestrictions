/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualNatural

/-!
Gluing compatible finite-site log-prices over an arbitrary nonempty site set.
The finite retractions are needed only to construct approximating functionals.
Each evaluation is exactly constant from some point on.
-/

open NumberField Filter Topology
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

local notation "Z" => (𝓞 ℚ)
variable {P : Type} [Nonempty P]

theorem exists_finite_push (X : TensorClass Z P) :
    ∃ (s : Finset P) (_ : Nonempty s) (Y : TensorClass Z s),
      TensorClass.push Subtype.val Y = X := by
  classical
  obtain ⟨s,T,rfl⟩ := X.exists_finset_push_classOf_eq
  let a := Classical.arbitrary P
  let S := insert a s
  let j : s → S := fun i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  refine ⟨S,⟨⟨a,by simp [S]⟩⟩,TensorClass.push j (classOf T.partitions T.weight),?_⟩
  rw [TensorClass.push_push]
  rfl

/-- Simultaneous realization of the prescribed values on all tests supported
by a fixed finite set, including tests that repeat or merge sites. -/
private theorem finite_approx (p : Obj ℚ P → ℝ) (hp : IsModRates p) (s : Finset P) :
    ∃ F : Functional Z P, ∀ {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]
      (f : Q → P), (∀ q, f q ∈ s) → ∀ x : Obj ℚ Q,
      (scaleEquiv Q (F.comap f)).val x = p (Obj.map f x) := by
  classical
  let a := Classical.arbitrary P
  let S := insert a s
  let _ : Nonempty S := ⟨⟨a,by simp [S]⟩⟩
  let u : S → P := Subtype.val
  let r := Function.invFun u
  let G := (scaleEquiv S).symm ⟨_,hp S⟩
  refine ⟨G.comap r,?_⟩
  intro Q _ _ _ f hf x
  have eq : u ∘ r ∘ f = f := by
    funext q
    exact Function.invFun_eq ⟨⟨f q,Finset.mem_insert_of_mem (hf q)⟩,rfl⟩
  rw [Functional.comap_comap,scaleEquiv_natural]
  unfold G
  rw [Equiv.apply_symm_apply]
  change p (Obj.map u (Obj.map (r ∘ f) x)) = _
  rw [Obj.map_map,eq]


omit [Nonempty P] in
private theorem stationary_limit (H : Finset P → Functional Z P)
    (h : ∀ X, ∃ v : ℝ, ∀ᶠ s in atTop, H s X = v) :
    ∃ F : Functional Z P, ∀ X, ∀ᶠ s in atTop, H s X = F X := by
  classical
  choose g hg using h
  have ht : Tendsto (fun s X => H s X) atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun X => tendsto_nhds_of_eventually_eq (hg X)
  have hg₀ : g 0 = 1 := by
    obtain ⟨s,hs⟩ := (hg 0).exists
    exact hs.symm.trans (H s).apply_zero
  have hg_add (X Y) : g (X+Y) = g X * g Y := by
    obtain ⟨s,hxy,hx,hy⟩ := ((hg (X+Y)).and ((hg X).and (hg Y))).exists
    rw [← hxy,← hx,← hy,Functional.apply_add]
  have hm : IsAsympMonotone g :=
    isClosed_setOf_isAsympMonotone.mem_of_tendsto ht
      (Eventually.of_forall fun s => (H s).isAsympMonotone)
  let F : Functional Z P :=
    { toFun := g
      map_zero_eq_one' := hg₀
      map_add_eq_mul' := hg_add
      isAsympMonotone' := hm }
  exact ⟨F,hg⟩

/-- Compatible prices on finite subsets determine exactly one functional on
the ambient set. It agrees on every finite test, for arbitrary site maps. -/
theorem glue_functional (p : Obj ℚ P → ℝ) (hp : IsModRates p) :
    ∃! F : Functional Z P, ∀ {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]
      (f : Q → P) (x : Obj ℚ Q),
      (scaleEquiv Q (F.comap f)).val x = p (Obj.map f x) := by
  classical
  choose H hH using finite_approx p hp
  have stable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] (f : Q → P) :
      ∃ G : Functional Z Q, (∀ᶠ s in atTop, (H s).comap f = G) ∧
        ∀ x, (scaleEquiv Q G).val x = p (Obj.map f x) := by
    let s₀ := Finset.univ.image f
    have mem (q) : f q ∈ s₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨(H s₀).comap f,?_,hH s₀ f mem⟩
    filter_upwards [eventually_ge_atTop s₀] with s hs
    apply (scaleEquiv Q).injective
    apply Subtype.ext
    funext x
    exact (hH s f (fun q => hs (mem q)) x).trans (hH s₀ f mem x).symm
  have station (X) : ∃ v : ℝ, ∀ᶠ s in atTop, H s X = v := by
    obtain ⟨s,ne,Y,rfl⟩ := exists_finite_push X
    obtain ⟨G,hG,_⟩ := stable (Subtype.val : s → P)
    exact ⟨G Y, hG.mono fun t ht => by rw [Functional.apply_push_eq_comap,ht]⟩
  obtain ⟨F,hF⟩ := stationary_limit H station
  have eval {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] (f : Q → P)
      (x : Obj ℚ Q) : (scaleEquiv Q (F.comap f)).val x = p (Obj.map f x) := by
    obtain ⟨G,hG,he⟩ := stable f
    have eq : F.comap f = G := by
      refine DFunLike.ext _ _ fun Y => ?_
      obtain ⟨s,h₁,h₂⟩ := ((hF (TensorClass.push f Y)).and hG).exists
      rw [Functional.apply_push_eq_comap, Functional.apply_push_eq_comap,h₂] at h₁
      exact h₁.symm
    rw [eq]
    exact he x
  refine ⟨F,eval,?_⟩
  intro G hG
  refine DFunLike.ext _ _ fun X => ?_
  obtain ⟨s,ne,Y,rfl⟩ := exists_finite_push X
  let f : s → P := Subtype.val
  have eq : G.comap f = F.comap f := by
    apply (scaleEquiv s).injective
    apply Subtype.ext
    funext x
    exact (hG f x).trans (eval f x).symm
  exact DFunLike.congr_fun eq Y

end
end Tensor.Actual
