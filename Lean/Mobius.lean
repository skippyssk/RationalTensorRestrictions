import SparseTest

/-!
Testing whether each site's range fits a prescribed set determines the sum
at every exact range. The full range picks out the permutations.
-/

namespace Eto.PermTest
open scoped Classical
open Finset

private theorem exact_range {A B : Type} [Fintype A] [DecidableEq B]
    (R : A → Finset B) (L : A → ℤ)
    (h : ∀ S : Finset B, (∑ f : A with R f ⊆ S, L f) = 0)
    (S : Finset B) : (∑ f : A with R f = S, L f) = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have H : (∑ T ∈ S.powerset, ∑ f : A with R f = T, L f) = 0 := by
      rw [sum_fiberwise_eq_sum_filter]
      simpa only [mem_powerset] using h S
    rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl S))] at H
    · exact H
    · intro T hT ne
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT,ne⟩)

theorem extract {P : Type} [Fintype P] [DecidableEq P] {d : ℕ}
    (L : (P → Fin d → Fin d) → ℤ)
    (h : ∀ S : Finset (P × Fin d),
      (∑ f : P → Fin d → Fin d, if ∀ p i, (p, f p i) ∈ S then L f else 0) = 0) :
    (∑ σ : P → Equiv.Perm (Fin d), L (fun p i => σ p i)) = 0 := by
  let R (f : P → Fin d → Fin d) := univ.image (fun a : P × Fin d => (a.1,f a.1 a.2))
  have zero : ∀ S : Finset (P × Fin d), (∑ f with R f ⊆ S, L f) = 0 := by
    intro S
    rw [sum_filter]
    simpa only [R,image_subset_iff,mem_univ,true_implies,Prod.forall] using h S
  refine Eq.trans ?_ (exact_range R L zero univ)
  refine sum_bij (fun σ _ p i => σ p i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _,eq_univ_of_forall ?_⟩
    rintro ⟨p,i⟩
    exact mem_image.mpr ⟨(p,(σ p).symm i),mem_univ _,Prod.ext rfl ((σ p).apply_symm_apply i)⟩
  · intro σ _ τ _ eq
    exact funext (fun p => Equiv.ext (fun i => congrFun (congrFun eq p) i))
  · intro f hf
    have sur (p : P) : Function.Surjective (f p) := by
      intro i
      have hi : (p,i) ∈ R f := (mem_filter.mp hf).2.symm ▸ mem_univ _
      obtain ⟨⟨q,j⟩,_,e⟩ := mem_image.mp hi
      obtain ⟨rfl,hj⟩ := Prod.mk.inj e
      exact ⟨j,hj⟩
    exact ⟨fun p => Equiv.ofBijective (f p)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur p,rfl⟩),mem_univ _,rfl⟩

end Eto.PermTest

#print axioms Eto.PermTest.extract
