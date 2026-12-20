import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Signed relations among bounded integral columns

Count subset sums on a maximal dissociated set of columns. Each remaining
column admits a signed relation with coefficient 1 at that column and all
other nonzero entries among the selected columns.
-/

namespace Eto.Cube

open Finset

variable {R D : Type} [Fintype D]

private def Independent (A : R → D → ℤ) (P : Finset D) : Prop :=
  ∀ v : D → ℤ, (∀ i, |v i| ≤ 1) → (∀ i ∉ P, v i = 0) →
    (∀ r, ∑ i, A r i * v i = 0) → v = 0

private theorem independent_empty (A : R → D → ℤ) : Independent A ∅ := by
  intro v _ hv _
  exact funext fun i => hv i (notMem_empty i)

private theorem insert_relation [DecidableEq D] (A : R → D → ℤ) {P : Finset D} {i : D}
    (hp : Independent A P) (h : ¬ Independent A (insert i P)) :
    ∃ v : D → ℤ, v i = 1 ∧ (∀ j, |v j| ≤ 1) ∧
      (∀ j, j ≠ i → j ∉ P → v j = 0) ∧ (∀ r, ∑ j, A r j * v j = 0) := by
  unfold Independent at h
  push Not at h
  obtain ⟨v,hv,hs,hk,hn⟩ := h
  have support (j : D) (hne : j ≠ i) (hj : j ∉ P) : v j = 0 :=
    hs j (by simp [hne,hj])
  have hi : v i ≠ 0 := by
    intro hi
    apply hn
    refine hp v hv (fun j hj => ?_) hk
    rcases eq_or_ne j i with rfl | hji
    · exact hi
    · exact support j hji hj
  have h1 : v i = 1 ∨ v i = -1 := by
    have := abs_le.mp (hv i)
    omega
  rcases h1 with h1 | h1
  · exact ⟨v,h1,hv,support,hk⟩
  · exact ⟨fun j => - v j, by simp [h1],fun j => by simpa using hv j,
      fun j hji hj => by simp [support j hji hj],fun r => by simp [hk r]⟩

variable [Fintype R]

private theorem subset_bound (A : R → D → ℤ) {B : ℕ} (hA : ∀ r i, |A r i| ≤ (B : ℤ))
    (P : Finset D) (h : Independent A P) :
    2 ^ P.card ≤ (2 * Fintype.card D * B + 1) ^ Fintype.card R := by
  classical
  let bit (s : Finset D) (i : D) : ℤ := if i ∈ s then 1 else 0
  let val (s : Finset D) (r : R) := ∑ i, A r i * bit s i
  let m : ℤ := (Fintype.card D : ℤ) * B
  have bound (s : Finset D) (r : R) : val s r ∈ Icc (-m) m := by
    rw [mem_Icc, ← abs_le]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hs (i : D) (_ : i ∈ univ) : |A r i * bit s i| ≤ (B : ℤ) := by
      by_cases hi : i ∈ s
      · simpa [bit,hi] using hA r i
      · simp [bit,hi]
    simpa [m,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hs
  let F : ↥P.powerset → R → ↥(Icc (-m) m) :=
    fun s r => ⟨val s.val r, bound s.val r⟩
  have inj : Function.Injective F := by
    intro s t he
    let v : D → ℤ := fun i => bit s.val i - bit t.val i
    have hv : v = 0 := by
      apply h
      · intro i
        unfold v bit
        split <;> split <;> decide
      · intro i hi
        have hs := mt (show i ∈ s.val → i ∈ P from fun h => mem_powerset.mp s.property h) hi
        have ht := mt (show i ∈ t.val → i ∈ P from fun h => mem_powerset.mp t.property h) hi
        simp [v,bit,hs,ht]
      · intro r
        have eq : val s.val r = val t.val r := congrArg Subtype.val (congrFun he r)
        simp only [v, mul_sub, sum_sub_distrib]
        exact sub_eq_zero.mpr eq
    apply Subtype.ext
    ext i
    have eq : bit s.val i = bit t.val i := sub_eq_zero.mp (congrFun hv i)
    by_cases hs : i ∈ s.val <;> by_cases ht : i ∈ t.val <;> simp_all only
      [bit,↓reduceIte,one_ne_zero,zero_ne_one]
  have size : (Icc (-m) m).card = 2 * Fintype.card D * B + 1 := by
    rw [Int.card_Icc, Nat.mul_assoc]
    unfold m
    omega
  simpa only [Fintype.card_coe,card_powerset,Fintype.card_fun,size] using
    Fintype.card_le_of_injective F inj

/-- If no nonzero signed vector lies in the kernel, all subset sums differ. -/
theorem cube_bound (A : R → D → ℤ) {B : ℕ} (hA : ∀ r i, |A r i| ≤ (B : ℤ))
    (h : ∀ v : D → ℤ, (∀ i, |v i| ≤ 1) → (∀ r, ∑ i, A r i * v i = 0) → v = 0) :
    2 ^ Fintype.card D ≤ (2 * Fintype.card D * B + 1) ^ Fintype.card R := by
  simpa only [card_univ] using subset_bound A hA univ (fun v hv _ => h v hv)

/-- A bounded set of pivot columns controls all the others by signed relations. -/
theorem pivots (A : R → D → ℤ) {B : ℕ} (hA : ∀ r i, |A r i| ≤ (B : ℤ))
    {L : ℕ} (hL : 2 * Fintype.card D * B + 1 ≤ 2 ^ L) :
    ∃ P : Finset D, P.card ≤ Fintype.card R * L ∧
      ∀ i ∉ P, ∃ v : D → ℤ, v i = 1 ∧ (∀ j, |v j| ≤ 1) ∧
        (∀ j, j ≠ i → j ∉ P → v j = 0) ∧ (∀ r, ∑ j, A r j * v j = 0) := by
  classical
  let T := univ.filter (Independent A)
  have ht : T.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _,independent_empty A⟩⟩
  obtain ⟨P,hP,hmax⟩ := T.exists_max_image card ht
  have hp := (mem_filter.mp hP).2
  refine ⟨P,?_,fun i hi => insert_relation A hp ?_⟩
  · apply (Nat.pow_le_pow_iff_right (by decide : (1 : ℕ) < 2)).mp
    rw [Nat.mul_comm, pow_mul]
    exact (subset_bound A hA P hp).trans (Nat.pow_le_pow_left hL _)
  · intro h
    have := hmax (insert i P) (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [card_insert_of_notMem hi] at this
    omega

end Eto.Cube
