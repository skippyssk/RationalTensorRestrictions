import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A fixed choice of solution from at most r equations -/
namespace Eto.Hidden
open scoped Classical

/-- Solve the listed rows, ignoring empty slots. The chosen solution
depends only on the matrix and the list, even if several solutions exist. -/
noncomputable def solve {T : Type} {r : ℕ} (U : T → Fin r → ℚ) (a : Fin r → Option T) :
    Fin r → ℚ :=
  if h : ∃ d : Fin r → ℚ, ∀ j i, a j = some i → U i ⬝ᵥ d = 1
  then h.choose else 0

theorem compress {T : Type} [Fintype T] {r : ℕ} (U : T → Fin r → ℚ)
    (S : Set T) (c : Fin r → ℚ) (h : ∀ i ∈ S, U i ⬝ᵥ c = 1) :
    ∃ a : Fin r → Option T, ∀ i ∈ S, U i ⬝ᵥ solve U a = 1 := by
  obtain ⟨B,sub,_,sp,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ U) (Set.empty_subset S)
  have li : LinearIndependent ℚ (fun i : B => U i.val) := ind
  have size : Fintype.card B ≤ Fintype.card (Fin r) := by
    simpa only [Module.finrank_pi] using li.fintype_card_le_finrank
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let a (j : Fin r) : Option T :=
    if ex : ∃ i : B, f i = j then some ex.choose.val else none
  have fill (i : B) : a (f i) = some i.val := by
    have ex : ∃ b : B, f b = f i := ⟨i,rfl⟩
    unfold a
    rw [dite_eq_left ex,f.injective ex.choose_spec]
  have sat : ∃ d : Fin r → ℚ, ∀ j i, a j = some i → U i ⬝ᵥ d = 1 := by
    refine ⟨c,fun j i hi => h i ?_⟩
    unfold a at hi
    split at hi
    · rename_i ex
      rw [← Option.some.inj hi]
      exact sub ex.choose.property
    · contradiction
  have picked : ∀ j i, a j = some i → U i ⬝ᵥ solve U a = 1 := by
    rw [solve,dite_eq_left sat]
    exact sat.choose_spec
  have agree (x : Fin r → ℚ) (hx : x ∈ Submodule.span ℚ (U '' B)) :
      x ⬝ᵥ solve U a = x ⬝ᵥ c := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact (picked _ _ (fill ⟨i,hi⟩)).trans (h i (sub hi)).symm
    | zero => rw [zero_dotProduct,zero_dotProduct]
    | add x y _ _ hx hy => rw [add_dotProduct,add_dotProduct,hx,hy]
    | smul s x _ hx => rw [smul_dotProduct,smul_dotProduct,hx]
  exact ⟨a,fun i hi => (agree _ (sp (Set.mem_image_of_mem U hi))).trans (h i hi)⟩

end Eto.Hidden
