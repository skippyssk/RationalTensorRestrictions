import PairPatch
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Charging the quotient dimension of missing slices

Missing slices can be selected among actual slices of the target. A
single contracted supply matrix of rank b allows each new copy to handle
up to b units of matrix rank. All coefficients at the last site are free.
-/

namespace Eto.Rebuild
open Submodule
noncomputable section

section Quotient

variable {V F G : Type} [AddCommGroup V] [Module ℚ V]

/-- Dimension contributed by the target modulo the already generated space. -/
def defect (S : G → V) (t : F → V) : ℕ :=
  Module.finrank ℚ (span ℚ (Set.range ((span ℚ (Set.range S)).mkQ ∘ t)))

/-- Pick a basis among images of target vectors in the quotient. -/
theorem select_missing [Fintype F] (S : G → V) (t : F → V) :
    ∃ (K : Type) (_ : Fintype K) (i : K → F), Fintype.card K = defect S t ∧
      ∀ f, t f ∈ span ℚ (Set.range (Sum.elim S (t ∘ i))) := by
  classical
  let P := span ℚ (Set.range S)
  let v := P.mkQ ∘ t
  obtain ⟨K,_,_,sp,li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ v) (Set.empty_subset (Set.univ : Set F))
  let i := fun k : K => k.val
  have eq : v '' K = Set.range (v ∘ i) := by
    ext x
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨⟨f,hf⟩,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k.val,k.property,rfl⟩
  rw [Set.image_univ,eq] at sp
  refine ⟨K,inferInstance,i,?_,?_⟩
  · have e : span ℚ (Set.range v) = span ℚ (Set.range (v ∘ i)) :=
      le_antisymm (span_le.mpr sp) (span_mono (Set.range_comp_subset_range _ _))
    change Fintype.card K = Module.finrank ℚ (span ℚ (Set.range v))
    rw [e]
    exact (finrank_span_eq_card (show LinearIndependent ℚ (v ∘ i) from li)).symm
  intro f
  let Q := span ℚ (Set.range (Sum.elim S (t ∘ i)))
  have sub : P ≤ Q := span_mono (by
    rintro _ ⟨g,rfl⟩
    exact ⟨.inl g,rfl⟩)
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp (sp (Set.mem_range_self f))
  let m := ∑ k, c k • t (i k)
  have hm : m ∈ Q := Q.sum_mem (fun k _ => Q.smul_mem _ (subset_span ⟨.inr k,rfl⟩))
  have diff : t f - m ∈ P := by
    rw [← ker_mkQ P, LinearMap.mem_ker,map_sub]
    unfold m
    rw [map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hc.symm
  exact (Q.sub_mem_iff_left hm).mp (sub diff)
end Quotient

variable {D E F X Y Z W K : Type} [Fintype D] [Fintype E]

theorem split_rank (t : Matrix D E ℚ) {L b : ℕ} (h : t.rank ≤ L*b) :
    ∃ U : Fin L → Matrix D E ℚ, (∀ l, (U l).rank ≤ b) ∧ ∑ l, U l = t := by
  have hr : t.rank ≤ (1 : Matrix (Fin L × Fin b) (Fin L × Fin b) ℚ).rank := by
    simpa only [Matrix.rank_one,Fintype.card_prod,Fintype.card_fin] using h
  obtain ⟨A,B,hh⟩ := factor t 1 hr
  rw [Matrix.mul_one] at hh
  let A' := fun l => Matrix.of fun d i => A d (l,i)
  let B' := fun l => Matrix.of fun i e => B (l,i) e
  refine ⟨fun l => A' l * B' l,fun l => ?_,?_⟩
  · exact (Matrix.rank_mul_le_left _ _).trans
      ((A' l).rank_le_card_width.trans_eq (Fintype.card_fin _))
  · rw [← hh]
    ext d e
    simp only [Matrix.sum_apply,Matrix.mul_apply,A',B',Matrix.of_apply,Fintype.sum_prod_type]

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype K]

/-- Index all available matrix slices before rebuilding the third site. -/
def columns (u : X → Y → Z → ℚ) (A : W → D → X → ℚ) (B : W → E → Y → ℚ)
    (i : W × Z) : Matrix D E ℚ := column u (A i.1) (B i.1) i.2

/-- Any extension of the available slice space by K matrices of rank at
most L times an available contraction costs at most |W| + |K| L images. -/
theorem patch_budget (u : X → Y → Z → ℚ) (A : W → D → X → ℚ) (B : W → E → Y → ℚ)
    (t : F → Matrix D E ℚ) (U : K → Matrix D E ℚ) (a : K → Z → ℚ) {L : ℕ}
    (rank : ∀ k, (U k).rank ≤ L * (slice u (a k)).rank)
    (sp : ∀ f, t f ∈ span ℚ (Set.range (Sum.elim (columns u A B) U))) :
    ∃ (A' : W ⊕ (K × Fin L) → D → X → ℚ) (B' : W ⊕ (K × Fin L) → E → Y → ℚ)
      (C' : W ⊕ (K × Fin L) → F → Z → ℚ),
      ∀ d e f, t f d e = ∑ w, image u (A' w) (B' w) (C' w) d e f := by
  choose V rV hV using fun k => split_rank (U k) (rank k)
  apply patch_span u A B t (fun i : K × Fin L => V i.1 i.2) (fun i => a i.1)
    (fun i => rV i.1 i.2)
  intro f
  let Q := span ℚ (Set.range (Sum.elim (columns u A B) (fun i : K × Fin L => V i.1 i.2)))
  have sub : span ℚ (Set.range (Sum.elim (columns u A B) U)) ≤ Q := by
    apply span_le.mpr
    rintro m ⟨i,rfl⟩
    cases i with
    | inl j => exact subset_span ⟨.inl j,rfl⟩
    | inr k =>
      change U k ∈ Q
      rw [← hV k]
      exact Q.sum_mem fun l _ => subset_span ⟨.inr (k,l),rfl⟩
  exact sub (sp f)

/-- Charge only for a basis of the missing quotient. In particular the
number of different original target slices need not be small. -/
theorem repair [Fintype F] (u : X → Y → Z → ℚ) (A : W → D → X → ℚ) (B : W → E → Y → ℚ)
    (t : F → Matrix D E ℚ) (a : F → Z → ℚ) {L : ℕ}
    (rank : ∀ f, (t f).rank ≤ L * (slice u (a f)).rank) :
    ∃ (H : Type) (_ : Fintype H) (A' : H → D → X → ℚ) (B' : H → E → Y → ℚ)
      (C' : H → F → Z → ℚ),
      Fintype.card H = Fintype.card W + defect (columns u A B) t * L ∧
      ∀ d e f, t f d e = ∑ w, image u (A' w) (B' w) (C' w) d e f := by
  obtain ⟨K,inst,i,cnt,sp⟩ := select_missing (columns u A B) t
  obtain ⟨A',B',C',exact'⟩ := patch_budget u A B t (t ∘ i) (a ∘ i) (L := L)
    (fun k => rank (i k)) sp
  refine ⟨W ⊕ (K × Fin L),inferInstance,A',B',C',?_,exact'⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,cnt]

end
end Eto.Rebuild

#print axioms Eto.Rebuild.select_missing
#print axioms Eto.Rebuild.split_rank
#print axioms Eto.Rebuild.patch_budget
#print axioms Eto.Rebuild.repair
