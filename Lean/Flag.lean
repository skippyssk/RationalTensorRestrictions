import Cube
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# A signed basis for a finite descending flag

Start at the strongest level and extend its independent set with signed
rows as the test weakens. The number of basis rows missing from a level
is bounded by counting pivots for any integral test implying that level.
-/

namespace Eto.Cube

open Module Submodule

variable {D : Type}

/-- A signed basis with an assigned level for each row. At every threshold,
the rows reaching that threshold span all signed rows passing the test. -/
def adapted (T : ℕ) (good : ℕ → (D → ℤ) → Prop) (b : D → D → ℤ) (l : D → ℕ) : Prop :=
  (∀ i j, |b i j| ≤ 1) ∧
  LinearIndependent ℚ (fun i j => (b i j : ℚ)) ∧
  (∀ i, l i ≤ T ∧ good (l i) (b i)) ∧
  ∀ t ≤ T, ∀ v : D → ℤ, (∀ j, |v j| ≤ 1) → good t v →
    (fun j => (v j : ℚ)) ∈ span ℚ
      (Set.range fun i : {i // t ≤ l i} => fun j => (b i.val j : ℚ))

private theorem nested_span {Z : Type} (T : ℕ) (S : ℕ → Set Z) (hs : Antitone S)
    (f : Z → D → ℚ) {k : ℕ} (hk : k ≤ T) :
    ∃ F ⊆ S k, LinearIndepOn ℚ f F ∧
      ∀ t, k ≤ t → t ≤ T → ∀ z ∈ S t, f z ∈ span ℚ (f '' (F ∩ S t)) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    obtain ⟨F,hF,_,sp,li⟩ :=
      exists_linearIndepOn_extension (linearIndepOn_empty ℚ f) (Set.empty_subset (S T))
    refine ⟨F,hF,li,?_⟩
    intro t ht ht' z hz
    obtain rfl := le_antisymm ht ht'
    rw [Set.inter_eq_self_of_subset_left hF]
    exact sp (Set.mem_image_of_mem f hz)
  | of_succ k hk ih =>
    obtain ⟨F,hF,li,sp⟩ := ih
    obtain ⟨G,hG,hFG,sp',li'⟩ :=
      exists_linearIndepOn_extension li (hF.trans (hs (Nat.le_succ k)))
    refine ⟨G,hG,li',?_⟩
    intro t ht ht' z hz
    rcases ht.eq_or_lt with rfl | ht
    · rw [Set.inter_eq_self_of_subset_left hG]
      exact sp' (Set.mem_image_of_mem f hz)
    · exact span_mono (Set.image_mono (Set.inter_subset_inter_left _ hFG)) (sp t ht ht' z hz)

variable [Fintype D]

/-- The level-zero signed rows contain the standard basis. -/
private theorem full_span (F : Set (D → ℤ))
    (sp : ∀ v : D → ℤ, (∀ j, |v j| ≤ 1) →
      (fun j => (v j : ℚ)) ∈ span ℚ (Set.range (fun i : F => fun j => (i.val j : ℚ)))) :
    span ℚ (Set.range (fun i : F => fun j => (i.val j : ℚ))) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun ℚ D).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  let v : D → ℤ := Pi.single i 1
  have e : (Pi.basisFun ℚ D) i = (fun j => (v j : ℚ)) := by
    ext j
    rw [Pi.basisFun_apply]
    by_cases h : j = i <;> simp [v,h]
  rw [e]
  exact sp v (fun j => by by_cases h : j = i <;> simp [v,h])

/-- One signed basis adapted simultaneously to all tests up to T. -/
theorem flag (T : ℕ) (good : ℕ → (D → ℤ) → Prop)
    (zero : ∀ v, good 0 v)
    (mono : ∀ s t : ℕ, s ≤ t → ∀ v, good t v → good s v) :
    ∃ (b : D → D → ℤ) (l : D → ℕ), adapted T good b l := by
  classical
  let S (t : ℕ) : Set (D → ℤ) := {v | (∀ j, |v j| ≤ 1) ∧ good t v}
  have hs : Antitone S := fun s t h _ hv => ⟨hv.1,mono s t h _ hv.2⟩
  let f (v : D → ℤ) (j : D) := (v j : ℚ)
  obtain ⟨F,hF,li,sp⟩ := nested_span T S hs f (Nat.zero_le T)
  have ind : LinearIndependent ℚ (fun i : F => f i.val) := li
  have top : span ℚ (Set.range (fun i : F => f i.val)) = ⊤ := by
    refine full_span F fun v hv => ?_
    apply span_mono _ (sp 0 le_rfl (Nat.zero_le T) v ⟨hv,zero v⟩)
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1⟩,rfl⟩
  let _ : Finite F := ind.finite
  let _ : Fintype F := Fintype.ofFinite F
  have eq : Fintype.card D = Fintype.card F := by
    rw [← finrank_span_eq_card ind,top,finrank_top,Module.finrank_pi]
  let e : D ≃ F := Fintype.equivOfCardEq eq
  let b (i : D) := (e i).val
  let l (i : D) := Nat.findGreatest (fun t => good t (b i)) T
  refine ⟨b,l,fun i => (hF (e i).property).1,ind.comp e e.injective,
    fun i => ⟨Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := fun t => good t (b i)) (Nat.zero_le T) (zero (b i))⟩,?_⟩
  intro t ht v hv hg
  apply span_mono _ (sp t (Nat.zero_le t) ht v ⟨hv,hg⟩)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu.1⟩
  have he : b i = u := congrArg Subtype.val hi
  have hl : t ≤ l i := Nat.le_findGreatest ht (show good t (b i) by rw [he]; exact hu.2.2)
  exact ⟨⟨i,hl⟩,congrArg f he⟩

private theorem supported_independent (P : Finset D) (v : {i // i ∉ P} → D → ℤ)
    (diag : ∀ i, v i i.val = 1)
    (off : ∀ i j, j ≠ i.val → j ∉ P → v i j = 0) :
    LinearIndependent ℚ (fun i j => (v i j : ℚ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hi := congrFun ha i.val
  rw [Finset.sum_apply, Fintype.sum_eq_single i] at hi
  · simpa [diag] using hi
  · intro j hji
    have h : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
    simp [off j i.val h i.property]

/-- Any bounded integer array whose signed kernel passes level t bounds
the number of basis rows with level below t. -/
theorem flag_count {R : Type} [Fintype R] {T : ℕ} {good : ℕ → (D → ℤ) → Prop}
    {b : D → D → ℤ} {l : D → ℕ} (hf : adapted T good b l) {t : ℕ} (ht : t ≤ T)
    (A : R → D → ℤ) {B : ℕ} (hA : ∀ r i, |A r i| ≤ (B : ℤ))
    {L : ℕ} (hL : 2 * Fintype.card D * B + 1 ≤ 2 ^ L)
    (hk : ∀ v : D → ℤ, (∀ j, |v j| ≤ 1) → (∀ r, ∑ i, A r i * v i = 0) → good t v) :
    Fintype.card {i // l i < t} ≤ Fintype.card R * L := by
  classical
  obtain ⟨P,hP,hrel⟩ := pivots A hA hL
  choose v hd hv ho hker using fun i : {i // i ∉ P} => hrel i.val i.property
  have hi := supported_independent P v hd ho
  have hb : LinearIndependent ℚ (fun i : {i // t ≤ l i} => fun j => (b i.val j : ℚ)) :=
    hf.2.1.comp (fun i : {i // t ≤ l i} => i.val) Subtype.val_injective
  have le : span ℚ (Set.range (fun i j => (v i j : ℚ))) ≤
      span ℚ (Set.range (fun i : {i // t ≤ l i} => fun j => (b i.val j : ℚ))) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hf.2.2.2 t ht (v i) (hv i) (hk (v i) (hv i) (hker i))
  have size := Submodule.finrank_mono le
  rw [finrank_span_eq_card hi,finrank_span_eq_card hb] at size
  have left := Fintype.card_subtype_compl (fun i => i ∈ P)
  have right := Fintype.card_subtype_compl (fun i => t ≤ l i)
  simp only [not_le] at right
  rw [Fintype.card_coe] at left
  omega

end Eto.Cube
