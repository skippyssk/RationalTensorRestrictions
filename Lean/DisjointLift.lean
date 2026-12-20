import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A short signed identity away from any prescribed small subset of a finite group. -/
namespace Eto.PermTest
open Finset
open scoped Classical
noncomputable section
variable {G X : Type} [Group G] [Fintype G]

theorem avoid_ratios (F : Finset G) {M : ℕ}
    (hsize : (2*F.card+1)*M ≤ Fintype.card G) :
    ∃ U : Finset G, U.card = M ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → i⁻¹*j ∉ F := by
  let B := insert (1:G) (F ∪ F.image Inv.inv)
  have hinv (i : G) (hi : i ∈ B) : i⁻¹ ∈ B := by
    simp only [B,mem_insert,mem_union,mem_image] at hi ⊢
    rcases hi with rfl | hi | ⟨j,hj,rfl⟩
    · simp
    · exact Or.inr (Or.inr ⟨i,hi,rfl⟩)
    · exact Or.inr (Or.inl (by simpa))
  have hB : B.card ≤ 2*F.card+1 := by
    have h₁ := card_insert_le (1:G) (F ∪ F.image Inv.inv)
    have h₂ := card_union_le F (F.image Inv.inv)
    have h₃ : (F.image Inv.inv).card ≤ F.card := card_image_le
    unfold B
    omega
  let good (S : Finset G) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i⁻¹*j ∉ B
  let T := univ.filter good
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good]⟩⟩
  obtain ⟨S,hS,maximal⟩ := T.exists_max_image card ht
  have hs := (mem_filter.mp hS).2
  have cover (g : G) : ∃ i ∈ S, i⁻¹*g ∈ B := by
    by_contra! bad
    have fresh : g ∉ S := fun h => bad g h (by simp [B])
    have add : good (insert g S) := by
      intro i hi j hj hne
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · exact (hne rfl).elim
      · intro h
        exact bad j hj' (by simpa using hinv _ h)
      · exact bad i hi'
      · exact hs i hi' j hj' hne
    have larger := maximal _ (mem_filter.mpr ⟨mem_univ _,add⟩)
    rw [card_insert_of_notMem fresh] at larger
    omega
  have all : (univ : Finset G) ⊆ (B ×ˢ S).image (fun p => p.2*p.1) := by
    intro g _
    obtain ⟨i,hi,hg⟩ := cover g
    exact mem_image.mpr ⟨(i⁻¹*g,i),mem_product.mpr ⟨hg,hi⟩,by simp⟩
  have hl : M ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*F.card+1 by omega)
    refine hsize.trans ?_
    rw [← card_univ]
    exact (card_le_card all).trans (card_image_le.trans
      ((card_product B S).le.trans (Nat.mul_le_mul_right _ hB)))
  obtain ⟨U,hU,sz⟩ := exists_subset_card_eq hl
  exact ⟨U,sz,fun i hi j hj hne h => hs i (hU hi) j (hU hj) hne
    (mem_insert_of_mem (mem_union_left _ h))⟩

variable [Fintype X] (f : G → X → ℤ)
  (hw : ∀ g x, f g x = 0 ∨ f g x = 1)
  (invar : ∀ (w : G → ℤ) (a : G), (∀ x, ∑ g, w g * f g x = 0) →
    ∀ x, ∑ g, w g * f (a*g) x = 0)

include hw

omit [Group G] in
private theorem collision (U : Finset G)
    (hc : (U.card+1)^(Fintype.card X) < 2^U.card) :
    ∃ (w : G → ℤ) (i : G), i ∈ U ∧ |w i| = 1 ∧ (∀ g, |w g| ≤ 1) ∧
      (∀ g ∉ U, w g = 0) ∧ ∀ x, ∑ g, w g * f g x = 0 := by
  let bit (s : Finset G) (i : G) : ℤ := if i ∈ s then 1 else 0
  let val (s : Finset G) (x : X) : ℤ := ∑ i, bit s i * f i x
  have bound (s : ↥U.powerset) (x : X) : val s.val x ∈ Icc 0 (U.card : ℤ) := by
    rw [mem_Icc]
    have eq : val s.val x = ∑ i ∈ s.val, f i x := by simp [val,bit,ite_mul]
    rw [eq]
    constructor
    · exact sum_nonneg fun i _ => by rcases hw i x with h|h <;> simp [h]
    · have hcard : s.val.card ≤ U.card := card_le_card (mem_powerset.mp s.property)
      calc
        _ ≤ ∑ _ ∈ s.val, (1:ℤ) :=
          sum_le_sum fun i _ => by rcases hw i x with h|h <;> simp [h]
        _ ≤ _ := by simpa
  let A : ↥U.powerset → X → ↥(Icc (0 : ℤ) (U.card : ℤ)) :=
    fun s x => ⟨val s.val x,bound s x⟩
  have fail : ¬Function.Injective A := by
    intro inj
    apply hc.not_ge
    have size : (Icc (0 : ℤ) (U.card : ℤ)).card = U.card+1 := by rw [Int.card_Icc]; omega
    simpa only [Fintype.card_coe,card_powerset,Fintype.card_fun,size] using
      Fintype.card_le_of_injective A inj
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨s,t,eq,ne⟩ := fail
  let w : G → ℤ := fun i => bit s.val i - bit t.val i
  have off (g : G) (hg : g ∉ U) : w g = 0 := by
    have hs : g ∉ s.val := fun h => hg (mem_powerset.mp s.property h)
    have ht : g ∉ t.val := fun h => hg (mem_powerset.mp t.property h)
    simp [w,bit,hs,ht]
  have small (g : G) : |w g| ≤ 1 := by unfold w bit; split <;> split <;> decide
  have exists_nonzero : ∃ i, w i ≠ 0 := by
    by_contra! h
    apply ne
    apply Subtype.ext
    ext i
    have e : bit s.val i = bit t.val i := sub_eq_zero.mp (h i)
    by_cases hs : i ∈ s.val <;> by_cases ht : i ∈ t.val <;> simp_all only
      [bit,↓reduceIte,one_ne_zero,zero_ne_one]
  obtain ⟨i,hi⟩ := exists_nonzero
  refine ⟨w,i,by by_contra h; exact hi (off i h),?_,small,off,?_⟩
  · exact le_antisymm (small i) (by have := abs_pos.mpr hi; omega)
  · intro x
    have h : val s.val x = val t.val x := congrArg Subtype.val (congrFun eq x)
    simp only [w,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr h

include invar

theorem avoid_lift (F : Finset G) {M : ℕ}
    (hsize : (2*F.card+1)*M ≤ Fintype.card G)
    (hc : (M+1)^(Fintype.card X) < 2^M) :
    ∃ w : G → ℤ, (∀ g, |w g| ≤ 1) ∧ (∀ g ∈ F, w g = 0) ∧
      (∃ S : Finset G, S.card ≤ M ∧ Disjoint S F ∧ ∀ g ∉ S, w g = 0) ∧
      ∀ x, ∑ g, w g * f g x = f 1 x := by
  obtain ⟨U,sz,ok⟩ := avoid_ratios F hsize
  obtain ⟨v,i,hi,hvi,hv,off,hz⟩ := collision f hw U (by rwa [sz])
  let w (g : G) := if g = 1 then 0 else -(v i) * v (i*g)
  let S := (U.erase i).image (fun j => i⁻¹*j)
  have disj : Disjoint S F := by
    apply disjoint_left.mpr
    intro g hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact ok i hi j mem ne.symm
  have away (g : G) (hg : g ∉ S) : w g = 0 := by
    by_cases he : g = 1
    · simp [w,he]
    have hne : i*g ≠ i := by simpa using he
    have no : i*g ∉ U :=
      fun h => hg (mem_image.mpr ⟨i*g,mem_erase.mpr ⟨hne,h⟩,by simp⟩)
    simp [w,off _ no]
  refine ⟨w,?_,fun g hg => away g (disjoint_right.mp disj hg),
    ⟨S,card_image_le.trans (card_erase_le.trans sz.le),disj,away⟩,?_⟩
  · intro g
    unfold w
    split
    · simp
    · rw [abs_mul,abs_neg,hvi,one_mul]
      exact hv _
  · intro x
    have tr := invar v i⁻¹ hz x
    have zero : ∑ g, v (i*g) * f g x = 0 := by
      rw [← Equiv.sum_comp (Equiv.mulLeft i)] at tr
      simpa using tr
    have one : v i * v i = 1 := by
      have h : v i = 1 ∨ v i = -1 := by
        rcases le_total 0 (v i) with h|h
        · exact Or.inl ((abs_of_nonneg h).symm.trans hvi)
        · exact Or.inr (by rw [abs_of_nonpos h] at hvi; omega)
      rcases h with h|h <;> simp [h]
    calc
      _ = ∑ g : G, ((if (1:G) = g then f 1 x else 0) -
          v i * (v (i*g) * f g x)) := by
        apply sum_congr rfl
        intro g _
        by_cases he : g = 1
        · simp [w,he,←mul_assoc,one]
        · simp [w,he,Ne.symm he,mul_assoc]
      _ = _ := by rw [sum_sub_distrib,←mul_sum,zero]; simp

/-- Use a distinct set of group elements for each summand of a scalar.
The support bound is uniform over all scalars of magnitude at most N. -/
theorem many_lift {M N : ℕ} (hsize : (2*(N*M)+1)*M ≤ Fintype.card G)
    (hc : (M+1)^(Fintype.card X) < 2^M) :
    ∀ z : ℤ, |z| ≤ (N:ℤ) → ∃ w : G → ℤ, (∀ g, |w g| ≤ 1) ∧
      (∃ S : Finset G, S.card ≤ N*M ∧ ∀ g ∉ S, w g = 0) ∧
      ∀ x, ∑ g, w g * f g x = z * f 1 x := by
  have positive (n : ℕ) (hn : n ≤ N) :
      ∃ w : G → ℤ, (∀ g, |w g| ≤ 1) ∧
        (∃ S : Finset G, S.card ≤ n*M ∧ ∀ g ∉ S, w g = 0) ∧
        ∀ x, ∑ g, w g * f g x = (n:ℤ) * f 1 x := by
    induction n with
    | zero => exact ⟨fun _ => 0,by simp,⟨∅,by simp⟩,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv,⟨F,hF,off⟩,ev⟩ := ih (by omega)
      have size : (2*F.card+1)*M ≤ Fintype.card G := by
        have bound := hF.trans (Nat.mul_le_mul_right M (show n ≤ N by omega))
        exact (Nat.mul_le_mul_right M (show 2*F.card+1 ≤ 2*(N*M)+1 by omega)).trans hsize
      obtain ⟨u,hu,hzero,⟨S,hS,_,away⟩,eu⟩ := avoid_lift f hw invar F size hc
      refine ⟨fun g => v g + u g,?_,⟨F ∪ S,?_,?_⟩,?_⟩
      · intro g
        by_cases hg : g ∈ F
        · simpa [hzero g hg] using hv g
        · simpa [off g hg] using hu g
      · rw [Nat.succ_mul]
        exact (card_union_le F S).trans (Nat.add_le_add hF hS)
      · intro g hg
        have h₁ : g ∉ F := fun h => hg (mem_union_left _ h)
        have h₂ : g ∉ S := fun h => hg (mem_union_right _ h)
        simp [off g h₁,away g h₂]
      · intro x
        simp only [add_mul,sum_add_distrib,ev,eu,Nat.cast_succ,one_mul]
  intro z hz
  have ha : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
  have hn : z.natAbs ≤ N := by omega
  obtain ⟨w,hw',⟨S,hs,off⟩,ew⟩ := positive _ hn
  have card : S.card ≤ N*M := hs.trans (Nat.mul_le_mul_right M hn)
  rcases le_total 0 z with h|h
  · refine ⟨w,hw',⟨S,card,off⟩,fun x => ?_⟩
    rw [ew,ha,abs_of_nonneg h]
  · refine ⟨fun g => -w g,fun g => by simpa using hw' g,
      ⟨S,card,fun g hg => by simp [off g hg]⟩,fun x => ?_⟩
    simp only [neg_mul,sum_neg_distrib,ew,ha,abs_of_nonpos h,neg_neg]

end
end Eto.PermTest

#print axioms Eto.PermTest.avoid_ratios
#print axioms Eto.PermTest.avoid_lift
#print axioms Eto.PermTest.many_lift
