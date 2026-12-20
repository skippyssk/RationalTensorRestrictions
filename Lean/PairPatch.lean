import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-! # Patching missing slices by fresh product maps

The third site selects a contracted supply matrix and can assign
independent coefficients to every output slice. The first two sites
are unrestricted, so only the matrix rank of a missing slice matters.
-/

namespace Eto.Rebuild
open LinearMap
noncomputable section

variable {D E F X Y Z : Type}

/-- Rank domination for arbitrary rectangular matrices, including rank zero. -/
theorem factor [Fintype D] [Fintype E] [Fintype X] [Fintype Y]
    (t : Matrix D E ℚ) (s : Matrix X Y ℚ) (h : t.rank ≤ s.rank) :
    ∃ (A : Matrix D X ℚ) (B : Matrix Y E ℚ), A * s * B = t := by
  classical
  let f := t.mulVecLin
  let g := s.mulVecLin
  have le : Module.finrank ℚ f.range ≤ Module.finrank ℚ g.range := h
  obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp le
  obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective (ker_eq_bot.mpr he)
  obtain ⟨p,hp⟩ := g.range.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr g.range.injective_subtype)
  obtain ⟨j,hj⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let a := f.range.subtype ∘ₗ l ∘ₗ p
  let b := j ∘ₗ e ∘ₗ f.rangeRestrict
  refine ⟨toMatrix' a, toMatrix' b, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_apply', Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  have section_eq (y : g.range) : g (j y) = g.range.subtype y :=
    congrArg g.range.subtype (LinearMap.congr_fun hj y)
  change f.range.subtype (l (p (g (j (e (f.rangeRestrict x)))))) = f x
  have proj (y : g.range) : p (g.range.subtype y) = y := LinearMap.congr_fun hp y
  have back (y : f.range) : l (e y) = y := LinearMap.congr_fun hl y
  rw [section_eq, proj, back]
  rfl

variable [Fintype X] [Fintype Y] [Fintype Z]

def slice (u : X → Y → Z → ℚ) (a : Z → ℚ) : Matrix X Y ℚ :=
  Matrix.of fun x y => ∑ z, a z * u x y z

def image (u : X → Y → Z → ℚ) (A : D → X → ℚ) (B : E → Y → ℚ) (C : F → Z → ℚ)
    (d : D) (e : E) (f : F) : ℚ :=
  ∑ x, ∑ y, ∑ z, A d x * B e y * C f z * u x y z

def column (u : X → Y → Z → ℚ) (A : D → X → ℚ) (B : E → Y → ℚ) (z : Z) :
    Matrix D E ℚ :=
  Matrix.of fun d e => ∑ x, ∑ y, A d x * B e y * u x y z

theorem from_columns (u : X → Y → Z → ℚ) (A : D → X → ℚ) (B : E → Y → ℚ)
    (C : F → Z → ℚ) (d : D) (e : E) (f : F) :
    ∑ z, C f z * column u A B z d e = image u A B C d e f := by
  simp only [column, Matrix.of_apply, image, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype D] [Fintype E]

/-- One new image of the original supply realizes an arbitrary coefficient
vector on a matrix whose rank fits inside a supply contraction. -/
theorem patch (u : X → Y → Z → ℚ) (a : Z → ℚ)
    (t : Matrix D E ℚ) (v : F → ℚ) (h : t.rank ≤ (slice u a).rank) :
    ∃ (A : D → X → ℚ) (B : E → Y → ℚ) (C : F → Z → ℚ),
      ∀ d e f, t d e * v f = image u A B C d e f := by
  obtain ⟨A,B,hAB⟩ := factor t (slice u a) h
  refine ⟨fun d x => A d x, fun e y => B y e, fun f z => v f * a z, ?_⟩
  intro d e f
  rw [← hAB]
  simp only [Matrix.mul_apply, slice, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, image]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

variable {W K : Type} [Fintype W] [Fintype K]

/-- Start with any W product maps on the first two sites. Extend their
slice span by K matrices whose ranks fit independently chosen supply
contractions. Realizing the whole target then needs only |W|+|K| images.
The third site of each of the original maps is freely rebuilt. -/
theorem patch_span (u : X → Y → Z → ℚ) (A : W → D → X → ℚ) (B : W → E → Y → ℚ)
    (t : F → Matrix D E ℚ) (U : K → Matrix D E ℚ) (a : K → Z → ℚ)
    (rank : ∀ k, (U k).rank ≤ (slice u (a k)).rank)
    (sp : ∀ f, t f ∈ Submodule.span ℚ (Set.range
      (Sum.elim (fun i : W × Z => column u (A i.1) (B i.1) i.2) U))) :
    ∃ (A' : W ⊕ K → D → X → ℚ) (B' : W ⊕ K → E → Y → ℚ) (C' : W ⊕ K → F → Z → ℚ),
      ∀ d e f, t f d e = ∑ w, image u (A' w) (B' w) (C' w) d e f := by
  choose c hc using fun f => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (sp f)
  choose L R H h using fun k => patch u (a k) (U k)
    (fun f => c f (.inr k)) (rank k)
  refine ⟨Sum.elim A L, Sum.elim B R, Sum.elim (fun w f z => c f (.inl (w,z))) H, ?_⟩
  intro d e f
  rw [← hc f]
  simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  congr 1
  · exact Finset.sum_congr rfl fun w _ =>
      from_columns u (A w) (B w) (fun f z => c f (.inl (w,z))) d e f
  · exact Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (h k d e f)

end
end Eto.Rebuild

#print axioms Eto.Rebuild.patch
#print axioms Eto.Rebuild.patch_span
