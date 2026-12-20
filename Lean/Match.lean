import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Distinct nonzero entries in distinct rows and columns -/

namespace Eto.Triangle

/-- The support of a family of independent rows meets Hall's condition.
Restriction to the columns touched by a subfamily preserves independence. -/
private theorem row_matching {X Y : Type} [Fintype X] [Fintype Y] (v : X → Y → ℚ)
    (hv : LinearIndependent ℚ v) :
    ∃ g : X → Y, Function.Injective g ∧ ∀ i, v i (g i) ≠ 0 := by
  classical
  let t (i : X) := Finset.univ.filter (fun j => v i j ≠ 0)
  have hall (s : Finset X) : s.card ≤ (s.biUnion t).card := by
    let u := s.biUnion t
    have h : LinearIndependent ℚ (fun (i : ↥s) (j : ↥u) => v i.val j.val) := by
      apply Fintype.linearIndependent_iff.mpr
      intro a ha
      apply Fintype.linearIndependent_iff.mp (hv.comp Subtype.val Subtype.val_injective) a
      funext j
      by_cases hj : j ∈ u
      · simpa only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
          Pi.zero_apply] using congrFun ha ⟨j,hj⟩
      · rw [Finset.sum_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have z : v i.val j = 0 := by
          by_contra ne
          exact hj (Finset.mem_biUnion.mpr
            ⟨i.val,i.property,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩)
        simp only [Function.comp_apply,Pi.smul_apply,z,smul_zero]
    simpa only [Module.finrank_pi,Fintype.card_coe] using h.fintype_card_le_finrank
  obtain ⟨g,hg,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨g,hg,fun i => (Finset.mem_filter.mp (mem i)).2⟩

/-- A rational matrix of rank at least |D| has a matching of size |D|
in its support. Neither row nor column indices are repeated. -/
theorem matching {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]
    (M : Matrix X Y ℚ) (h : Fintype.card D ≤ M.rank) :
    ∃ (f : D → X) (g : D → Y), Function.Injective f ∧ Function.Injective g ∧
      ∀ i, M (f i) (g i) ≠ 0 := by
  classical
  obtain ⟨S,_,_,sp,li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ M.row) (Set.empty_subset (Set.univ : Set X))
  rw [Set.image_univ, Set.image_eq_range] at sp
  have card : Fintype.card D ≤ Fintype.card S := by
    rw [M.rank_eq_finrank_span_row] at h
    exact h.trans ((Submodule.finrank_mono (Submodule.span_le.mpr sp)).trans
      (finrank_range_le_card (fun i : S => M.row i.val)))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  obtain ⟨g,hg,ne⟩ := row_matching (fun i : S => M.row i.val) li
  exact ⟨fun i => (e i).val,g ∘ e,Subtype.val_injective.comp e.injective,
    hg.comp e.injective,fun i => ne (e i)⟩

end Eto.Triangle
