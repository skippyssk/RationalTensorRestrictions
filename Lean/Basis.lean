import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A nonsingular minor preserving all integral row tests

Choose independent spanning rows over the rationals, then select as many
independent columns on those rows. The resulting minor has nonzero
determinant over the integers, including the rank-zero case.
-/
namespace Eto

theorem choose_minor {A W : Type} [Fintype A] [Fintype W] (R : W → A → ℤ) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (s : B → W) (b : B → A),
      Fintype.card B ≤ Fintype.card W ∧ Function.Injective b ∧
      Fintype.card B ≤ (Matrix.of fun i a => (R i a : ℚ)).rank ∧
      (Matrix.of (fun i j => R (s i) (b j))).det ≠ 0 ∧
      ∀ e : A → ℤ, (∀ i, ∑ a, e a * R (s i) a = 0) → ∀ w, ∑ a, e a * R w a = 0 := by
  classical
  let v (w : W) (a : A) := (R w a : ℚ)
  obtain ⟨S,_,_,sp,li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ v) (Set.empty_subset (Set.univ : Set W))
  let M : Matrix S A ℚ := Matrix.of fun i => v i.val
  have rows : LinearIndependent ℚ M.row := li
  obtain ⟨T,_,_,cover,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ M.col) (Set.empty_subset (Set.univ : Set A))
  rw [Set.image_univ,Set.image_eq_range] at cover
  have size : Fintype.card S ≤ Fintype.card T := by
    rw [← rows.rank_matrix,Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono (Submodule.span_le.mpr cover)).trans
      (finrank_range_le_card (fun j : T => M.col j.val))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let b (j : S) := (f j).val
  refine ⟨S,inferInstance,inferInstance,Subtype.val,b,Fintype.card_subtype_le _,
    Subtype.val_injective.comp f.injective,?_,?_,?_⟩
  · rw [← rows.rank_matrix]
    exact (Matrix.of v).rank_submatrix_le (fun i : S => i.val) id
  · let N : Matrix S S ℤ := Matrix.of (fun i j => R i.val (b j))
    let c := Int.castRingHom ℚ
    have independent : LinearIndependent ℚ (fun j : T => M.col j.val) := ind
    have cols : LinearIndependent ℚ (c.mapMatrix N).col := independent.comp f f.injective
    have nz := ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp cols)).ne_zero
    intro bad
    have eq : N.det = 0 := bad
    apply nz
    rw [← RingHom.map_det,eq,map_zero]
  · intro e h w
    have kill (x : A → ℚ) (hx : x ∈ Submodule.span ℚ (v '' S)) :
        (fun a => (e a : ℚ)) ⬝ᵥ x = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,hi,rfl⟩ := hx
        simp only [dotProduct,v]
        exact_mod_cast h ⟨i,hi⟩
      | zero => exact dotProduct_zero _
      | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,add_zero]
      | smul a x _ hx => rw [dotProduct_smul,hx,smul_zero]
    have z := kill _ (sp (Set.mem_image_of_mem v (Set.mem_univ w)))
    simp only [dotProduct,v] at z
    exact_mod_cast z

end Eto
