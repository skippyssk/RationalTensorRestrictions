import OrbitTest

/-! # A small permutation orbit cannot use many infrequent labels

If fixing any k positions leaves more than r distinct labels outside,
then the first k+1 positions offer at least (r+1) choices at each step.
All choices are genuine permutations of the given word.
-/

namespace Eto.Trains
open scoped Classical
open Finset
variable {W : Type} {d r k : ℕ}

def Sparse (w : Fin d → W) (r k : ℕ) : Prop :=
  ∃ s : Finset W, s.card ≤ r ∧ (univ.filter (fun i => w i ∉ s)).card ≤ k

private theorem many {w u : Fin d → W} (h : ¬Sparse w r k)
    (hu : u ∈ orbit w) {S : Finset (Fin d)} (hs : S.card ≤ k) :
    r < (Sᶜ.image u).card := by
  by_contra! small
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hu
  refine h ⟨_,small,(card_le_card (t := S.image σ) ?_).trans (card_image_le.trans hs)⟩
  intro i hi
  apply mem_image.mpr
  refine ⟨σ.symm i,?_,σ.apply_symm_apply i⟩
  by_contra hn
  exact (mem_filter.mp hi).2 (mem_image.mpr
    ⟨σ.symm i,mem_compl.mpr hn,by simp⟩)

private theorem branching {w : Fin d → W} (h : ¬Sparse w r k)
    (n : ℕ) (S : Finset (Fin d)) (hs : S.card + n ≤ k + 1)
    (u : Fin d → W) (hu : u ∈ orbit w) :
    (r+1)^n ≤ ((orbit w).filter fun v => ∀ i ∈ S, v i = u i).card := by
  induction n generalizing S u with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,fun _ _ => rfl⟩⟩
  | succ n ih =>
    let C := Sᶜ.image u
    have big : r < C.card := many h hu (by omega)
    obtain ⟨i,hi⟩ := (nonempty_of_ne_empty (show Sᶜ ≠ ∅ by
      intro e
      simp [C,e] at big))
    have fresh : i ∉ S := mem_compl.mp hi
    let A := (orbit w).filter fun v => ∀ j ∈ S, v j = u j
    let B (x : W) := A.filter fun v => v i = x
    have each (x : W) (hx : x ∈ C) : (r+1)^n ≤ (B x).card := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      let σ := Equiv.swap i j
      have he : (insert i S).card + n ≤ k + 1 := by
        rw [card_insert_of_notMem fresh]
        omega
      apply (ih (insert i S) he (u ∘ σ) (rotate hu σ)).trans
      apply card_le_card
      intro v hv
      obtain ⟨hv,e⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,fun p hp => ?_⟩,?_⟩
      · have p₁ : p ≠ i := fun hpi => fresh (hpi ▸ hp)
        have p₂ : p ≠ j := fun hpj => mem_compl.mp hj (hpj ▸ hp)
        rw [e p (mem_insert_of_mem hp),Function.comp_apply,Equiv.swap_apply_of_ne_of_ne p₁ p₂]
      · rw [e i (mem_insert_self ..),Function.comp_apply,Equiv.swap_apply_left]
    have disj : (C : Set W).PairwiseDisjoint B := by
      intro x _ y _ hxy
      apply disjoint_left.mpr
      intro v hx hy
      exact hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    calc
      _ = (r+1)*(r+1)^n := pow_succ' ..
      _ ≤ C.card * (r+1)^n := Nat.mul_le_mul_right _ big
      _ = ∑ _x ∈ C, (r+1)^n := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ C, (B x).card := sum_le_sum each
      _ = (C.biUnion B).card := (card_biUnion disj).symm
      _ ≤ A.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

theorem few_of_small (w : Fin d → W) {r k : ℕ}
    (small : (orbit w).card < (r+1)^(k+1)) : Sparse w r k := by
  by_contra h
  apply small.not_ge
  simpa using branching h (k+1) ∅ (by simp) w (mem_orbit w)

end Eto.Trains

#print axioms Eto.Trains.few_of_small
