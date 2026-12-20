import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
A partition of positions is encoded by its labels. Its seeds are the
nonempty fibres. A common multiple of all permitted seed sizes gives
full blocks of that exact size, plus one uniformly bounded remainder.
-/

open Finset
namespace EtoB2

variable {b q N r : ℕ}

/-- The regular blocks are labelled by their first coordinate.
The entire remainder has label `none`. -/
def block : ((Fin N × Fin q) ⊕ Fin r) → Option (Fin N)
  | .inl (i,_) => some i
  | .inr _ => none

/-- Choose a block length before choosing the partition or dimension. -/
theorem exists_common (b t : ℕ) :
    ∃ q : ℕ, t < q ∧ ∀ d : ℕ, 0 < d → d ≤ b → d ∣ q := by
  exact ⟨(b+t+1).factorial,(show t < b+t+1 by omega).trans_le (Nat.self_le_factorial _),
    fun _ h hd => Nat.dvd_factorial h (by omega)⟩

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]

/-- Once there are more than b*q positions, some seed size accounts
for more than q positions. Select exactly q of them in whole seeds. -/
private theorem extract (hd : ∀ d : ℕ, 0 < d → d ≤ b → d ∣ q)
    (σ : X → A) (hb : ∀ i, #{j | σ j = i} ≤ b)
    (big : b*q < Fintype.card X) :
    ∃ T : Finset A, #{x | σ x ∈ T} = q := by
  let f (i : A) := #{x | σ x = i}
  have pos (x : X) : 0 < f (σ x) := card_pos.mpr ⟨x,by simp⟩
  let colour (x : X) := f (σ x) - 1
  have many : ∃ j ∈ range b, q < #{x | colour x = j} := by
    by_contra! small
    have into : Set.MapsTo colour (univ : Finset X) (range b) := by
      intro x _
      have hi : f (σ x) ≤ b := hb _
      have lo := pos x
      exact mem_range.mpr (show f (σ x) - 1 < b by omega)
    apply big.not_ge
    rw [← card_univ,card_eq_sum_card_fiberwise into]
    exact (sum_le_card_nsmul _ _ q small).trans (by simp)
  obtain ⟨j,hj,m⟩ := many
  let S := univ.filter fun i => f i = j+1
  have size (T : Finset A) (hT : T ⊆ S) : #{x | σ x ∈ T} = #(T) * (j+1) := by
    rw [← sum_card_fiberwise_eq_card_filter univ T σ]
    change ∑ i ∈ T, f i = _
    rw [sum_congr (g := fun _ => j+1) rfl (fun i hi => (mem_filter.mp (hT hi)).2),
      sum_const]
    simp
  obtain ⟨k,hk⟩ := hd (j+1) (by omega) (mem_range.mp hj)
  have h : k ≤ #S := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1 by omega)
    rw [← hk,mul_comm (j+1),← size S (by exact Subset.rfl)]
    refine m.le.trans (card_le_card ?_)
    intro x hx
    have hx' : f (σ x) - 1 = j := (mem_filter.mp hx).2
    have := pos x
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  obtain ⟨T,hT,e⟩ := exists_subset_card_eq h
  exact ⟨T,by rw [size T hT,e,mul_comm,← hk]⟩

private def join :
    Fin q ⊕ ((Fin N × Fin q) ⊕ Fin r) ≃ ((Fin (1+N) × Fin q) ⊕ Fin r) :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
    (((Equiv.sumCongr (Equiv.uniqueProd (Fin q) (Fin 1)).symm (Equiv.refl _)).trans
      (Equiv.sumProdDistrib _ _ _).symm).trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))) (Equiv.refl _))

private theorem join_left (a b : Fin q) :
    block (join (N := N) (r := r) (.inl a)) = block (join (r := r) (.inl b)) := rfl

private theorem join_right (a : ((Fin N × Fin q) ⊕ Fin r)) :
    block (join (.inr a)) = (block a).map (Fin.natAdd 1) := by
  rcases a with ⟨i,j⟩ | u <;> rfl

/-- Generic seed labels. Labels with empty fibres are harmless. -/
theorem regroup_labels (hq : 0 < q) (hd : ∀ d : ℕ, 0 < d → d ≤ b → d ∣ q)
    (σ : X → A) (hb : ∀ i, #{j | σ j = i} ≤ b) :
    ∃ (N r : ℕ) (e : X ≃ ((Fin N × Fin q) ⊕ Fin r)),
      r ≤ b*q ∧ ∀ i j, σ i = σ j → block (e i) = block (e j) := by
  induction hn : Fintype.card X using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases h : Fintype.card X ≤ b*q
    · exact ⟨0,_,(Fintype.equivFin X).trans (Equiv.emptySum _ _).symm,
        h,fun _ _ _ => rfl⟩
    obtain ⟨T,hT⟩ := extract hd σ hb (lt_of_not_ge h)
    let p (x : X) := σ x ∈ T
    let _ : DecidablePred p := fun x => inferInstanceAs (Decidable (σ x ∈ T))
    have size : Fintype.card {x // p x} = q := by
      rw [Fintype.card_subtype]
      exact hT
    have lt : Fintype.card {x // ¬ p x} < n := by
      rw [Fintype.card_subtype_compl,size,hn]
      have : q ≤ n := size ▸ hn ▸ Fintype.card_subtype_le p
      omega
    let ρ (j : {x // ¬ p x}) := σ j
    have bound (i : A) : #{j | ρ j = i} ≤ b := by
      refine le_trans ?_ (hb i)
      rw [← Fintype.card_subtype,← Fintype.card_subtype]
      exact Fintype.card_le_of_injective (fun j => ⟨j.val.val,j.property⟩)
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : {x // σ x = i} => z.val) h)))
    obtain ⟨N,r,e,hr,keep⟩ := ih _ lt ρ bound rfl
    let u := Fintype.equivFinOfCardEq size
    refine ⟨1+N,r,((Equiv.sumCompl p).symm.trans (Equiv.sumCongr u e)).trans join,hr,?_⟩
    intro i j eq
    have agree : p i ↔ p j := by simp only [p,eq]
    by_cases pi : p i
    · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos pi,
        Equiv.sumCompl_symm_apply_of_pos (agree.mp pi),Equiv.sumCongr_apply,Sum.map_inl]
      exact join_left _ _
    · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg pi,
        Equiv.sumCompl_symm_apply_of_neg (mt agree.mpr pi),Equiv.sumCongr_apply,Sum.map_inr,
        join_right]
      exact congrArg _ (keep _ _ eq)

/-- On `Fin n`, the equivalence records an actual disjoint partition.
It respects every seed and the remainder is bounded independently of n. -/
theorem regroup {n : ℕ} (hq : 0 < q) (hd : ∀ d : ℕ, 0 < d → d ≤ b → d ∣ q)
    (σ : Fin n → Fin n) (hb : ∀ i, #{j | σ j = i} ≤ b) :
    ∃ (N r : ℕ) (e : Fin n ≃ ((Fin N × Fin q) ⊕ Fin r)),
      r ≤ b*q ∧ n = N*q + r ∧ ∀ i j, σ i = σ j → block (e i) = block (e j) := by
  obtain ⟨N,r,e,hr,h⟩ := regroup_labels hq hd σ hb
  exact ⟨N,r,e,hr,by simpa using Fintype.card_congr e,h⟩

end EtoB2
