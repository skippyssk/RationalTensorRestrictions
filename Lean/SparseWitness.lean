import OrbitFew

/-! Construct a separating symmetric multilinear test from a list of linear
forms. Each letter meets few rows, while the target meets every row. -/

namespace Eto.Trains
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
open Finset

variable {W X : Type} [Fintype X] {d : ℕ}

def sym_rows (R : Fin d → X → ℤ) (x : Fin d → X) : ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∏ i, R i (x (σ i))

omit [Fintype X] in
theorem sym_rows_perm (R : Fin d → X → ℤ) (σ : Equiv.Perm (Fin d)) (x : Fin d → X) :
    sym_rows R (x ∘ σ) = sym_rows R x :=
  Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin d) => ∏ i, R i (x (τ i)))

theorem sym_rows_value (R : Fin d → X → ℤ) (y : Fin d → X → ℤ) :
    (∑ x, sym_rows R x * sequence y x) =
      ∑ σ : Equiv.Perm (Fin d), ∏ i, ∑ a, R i a * y (σ i) a := by
  simp only [sym_rows,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl X)) _ _ fun x => ?_
  change _ = ∏ i, R i (x (σ i)) * y (σ i) (x (σ i))
  rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => y i (x i))]
  rfl

theorem sym_rows_nonzero (R : Fin d → X → ℤ) (v : X → ℤ)
    (hit : ∀ i, ∑ a, R i a * v a ≠ 0) :
    (∑ x, sym_rows R x * tpow v d x) ≠ 0 := by
  change (∑ x, sym_rows R x * sequence (fun _ => v) x) ≠ 0
  rw [sym_rows_value,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast Fintype.card_pos.ne')
    (prod_ne_zero_iff.mpr (fun i _ => hit i))

theorem sym_rows_zero {m r k : ℕ} (R : Fin d → X → ℤ) (z : W → X → ℤ)
    (few : ∀ b, (univ.filter fun i => ∑ a, R i a * z b a ≠ 0).card ≤ m)
    (bd : r*m + k < d) (w : Fin d → W) (hw : Sparse w r k) :
    ∑ x, sym_rows R x * value z w x = 0 := by
  obtain ⟨s,hs,ex⟩ := hw
  let N (b : W) := univ.filter fun i => ∑ a, R i a * z b a ≠ 0
  let E := univ.filter (fun i => w i ∉ s)
  unfold value
  rw [sym_rows_value]
  apply sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ : ∃ i, ∑ a, R i a * z (w (σ i)) a = 0 := by
    by_contra! hn
    have cover : (univ : Finset (Fin d)) ⊆ s.biUnion N ∪ E.image σ.symm := by
      intro i _
      apply mem_union.mpr
      by_cases h : w (σ i) ∈ s
      · exact .inl (mem_biUnion.mpr ⟨w (σ i), h, mem_filter.mpr ⟨mem_univ _, hn i⟩⟩)
      · exact .inr (mem_image.mpr ⟨σ i,mem_filter.mpr ⟨mem_univ _,h⟩,σ.symm_apply_apply i⟩)
    have small : (s.biUnion N).card ≤ r*m :=
      (card_biUnion_le_card_mul s N m (fun b _ => few b)).trans (Nat.mul_le_mul_right _ hs)
    have bad := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add small (card_image_le.trans ex)))
    rw [card_univ,Fintype.card_fin] at bad
    exact bd.not_ge bad
  exact prod_eq_zero (mem_univ i) hi

end Eto.Trains

#print axioms Eto.Trains.sym_rows_zero
#print axioms Eto.Trains.sym_rows_nonzero