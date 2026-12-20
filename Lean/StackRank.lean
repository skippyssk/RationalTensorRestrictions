import FlatFactor

namespace Eto.Rebuild

variable {W B D : Type} [Fintype W] [Fintype B] [Fintype D]

/-- A joint rank can be charged to individual local transformations. -/
theorem stackRank (R : W × B → D → ℚ) :
    (Matrix.of R).rank ≤ ∑ w, (Matrix.of fun j => R (w,j)).rank := by
  classical
  let A (w : W) := Matrix.of fun j => R (w,j)
  choose U V h using fun w => (Incidence.rank_factor (A w)).2
  let C := Σ w, Fin (A w).rank
  let M : Matrix (W × B) C ℚ := Matrix.of fun s t =>
    if s.1 = t.1 then U t.1 s.2 t.2 else 0
  let N : Matrix C D ℚ := Matrix.of fun t => V t.1 t.2
  have eq : Matrix.of R = M * N := by
    ext s d
    rw [Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_eq_single s.1]
    · simpa [A,M,N,Matrix.mul_apply] using
        congrArg (fun X => X s.2 d) (h s.1).symm
    · intro w hw
      simp [M,Ne.symm hw]
  rw [eq]
  apply (Matrix.rank_mul_le_left M N).trans
  apply M.rank_le_card_width.trans
  simp [C,A,Fintype.card_sigma]

theorem pickRank (R : W × B → D → ℚ) {m L : ℕ} (hm : 0 < m)
    (size : m ≤ L * (Matrix.of R).rank) :
    ∃ w, m ≤ L * Fintype.card W * (Matrix.of fun j => R (w,j)).rank := by
  have bd := size.trans (Nat.mul_le_mul_left _ (stackRank R))
  have pos : 0 < ∑ w, (Matrix.of fun j => R (w,j)).rank :=
    Nat.pos_of_mul_pos_left (hm.trans_le bd)
  obtain ⟨w,hw,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  obtain ⟨v,_,best⟩ := Finset.univ.exists_max_image (fun w => (Matrix.of fun j => R (w,j)).rank)
    ⟨w,hw⟩
  refine ⟨v,bd.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun w => (Matrix.of fun j => R (w,j)).rank) _ best

end Eto.Rebuild
#print axioms Eto.Rebuild.pickRank
