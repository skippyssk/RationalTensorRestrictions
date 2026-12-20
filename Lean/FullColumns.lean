import FlatRank

/-! A full column matrix admits a left inverse over ℚ. -/

namespace Eto.Incidence

theorem full_columns {D E : Type} [Fintype D] [Fintype E] [DecidableEq E]
    (M : Matrix D E ℚ) (h : M.rank = Fintype.card E) :
    ∃ L : Matrix E D ℚ, L * M = 1 := by
  choose l hl using fun i => Matrix.vecMul_surjective_iff_rank_eq_card.mpr h
    ((1 : Matrix E E ℚ) i)
  refine ⟨Matrix.of l,?_⟩
  ext i j
  exact congrFun (hl i) j

theorem singleton_equiv {P : Type} (I : P → Type) (p : P) :
    Nonempty (Label I {p} ≃ I p) :=
  ⟨Equiv.piUnique (fun i : ↥({p} : Finset P) => I i.val)⟩

end Eto.Incidence

#print axioms Eto.Incidence.full_columns
#print axioms Eto.Incidence.singleton_equiv
