import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank factorization of an arbitrary finite rectangular rational matrix,
with the reverse factorization through its image. -/

namespace Eto.Incidence
open LinearMap

theorem rank_factor {D E : Type} [Fintype D] [Fintype E] (M : Matrix D E ℚ) :
    (∃ (L : Matrix (Fin M.rank) D ℚ) (R : Matrix E (Fin M.rank) ℚ), L * M * R = 1) ∧
    (∃ (U : Matrix D (Fin M.rank) ℚ) (V : Matrix (Fin M.rank) E ℚ), U * V = M) := by
  classical
  let f := M.mulVecLin
  let e := LinearEquiv.ofFinrankEq (R := ℚ) f.range (Fin M.rank → ℚ)
    (by rw [Module.finrank_pi, Fintype.card_fin]; rfl)
  let u := f.range.subtype ∘ₗ e.symm.toLinearMap
  let v := e.toLinearMap ∘ₗ f.rangeRestrict
  have huv : u ∘ₗ v = f := by
    apply LinearMap.ext
    intro x
    simp [u,v]
  obtain ⟨l,hl⟩ := u.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (f.range.injective_subtype.comp e.symm.injective))
  obtain ⟨r,hr⟩ := v.exists_rightInverse_of_surjective
    (range_eq_top.mpr (e.surjective.comp f.surjective_rangeRestrict))
  have eq : toMatrix' u * toMatrix' v = M := by
    rw [← toMatrix'_comp, huv]
    unfold f
    rw [← Matrix.toLin'_apply', toMatrix'_toLin']
  refine ⟨⟨toMatrix' l, toMatrix' r, ?_⟩,⟨_,_,eq⟩⟩
  calc
    _ = toMatrix' l * (toMatrix' u * toMatrix' v) * toMatrix' r := by rw [eq]
    _ = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← toMatrix'_comp, ← toMatrix'_comp,
        hl, hr, toMatrix'_id, Matrix.one_mul]

end Eto.Incidence

#print axioms Eto.Incidence.rank_factor
