import AlphabetBase
import SparseWitness

/-! # An unbounded symmetric separator on the specified dictionary

Repeat one chain annihilator per group m+1 times, then sum its products
over all permutations. A chain letter hits no row. A coordinate spike
hits only the m+1 rows of its own group.
-/

namespace Eto.Alphabet
open Eto.Trains
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {m B : ℕ}

private def coeff (m B : ℕ) (i : Fin (m+1)) : ℤ := (-(B:ℤ))^(m-i.val)

private theorem next (j : Fin m) : coeff m B j.castSucc = -(B:ℤ) * coeff m B j.succ := by
  have e : m-j.castSucc.val = m-j.succ.val+1 := by
    rw [Fin.val_castSucc,Fin.val_succ]
    omega
  rw [coeff,coeff,e,pow_succ']

private theorem annihilate (j : Fin m) :
    ∑ i, coeff m B i * chain m B j i = 0 := by
  simp only [chain,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,next]
  ring

private theorem hit (m : ℕ) (hb : 2 ≤ B) : ∑ i, coeff m B i ≠ 0 := by
  rw [Fin.sum_univ_castSucc]
  have last : coeff m B (Fin.last m) = 1 := by simp [coeff]
  simp only [next,← Finset.mul_sum,last]
  intro h
  have dvd : (B:ℤ) ∣ 1 := by
    refine ⟨∑ i : Fin m, coeff m B i.succ,?_⟩
    rw [neg_mul] at h
    exact (neg_add_eq_zero.mp h).symm
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) dvd
  omega

variable (G : Type) [Fintype G] [DecidableEq G]

private def row (m B : ℕ) (g : G) (x : G × Fin (m+1)) : ℤ :=
  if x.1 = g then coeff m B x.2 else 0

private theorem chain_zero (m B : ℕ) (g : G) (j : Fin m) :
    ∑ x, row G m B g x * letter G m B (.inl j) x = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g]
  · simpa [letter,row] using (annihilate (B := B) j)
  · intro p hp
    simp [row,hp]

private theorem row_hit (m : ℕ) (hb : 2 ≤ B) (g : G) :
    ∑ x, row G m B g x * 1 ≠ 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single g]
  · simpa [row] using hit m hb
  · intro p hp
    simp [row,hp]

theorem witness {m B d r k : ℕ} (hd : d = Fintype.card G * (m+1))
    (hb : 2 ≤ B) (bd : r*(m+1)+k < d) :
    ∃ f : (Fin d → G × Fin (m+1)) → ℤ,
      (∀ (σ : Equiv.Perm (Fin d)) x, f (x ∘ σ) = f x) ∧
      (∀ w, Sparse w r k → ∑ x, f x * value (letter G m B) w x = 0) ∧
      (∑ x, f x * tpow (fun _ : G × Fin (m+1) => (1:ℤ)) d x) ≠ 0 := by
  let e : Fin d ≃ G × Fin (m+1) := Fintype.equivOfCardEq (by simp [hd])
  let R (i : Fin d) := row G m B (e i).1
  refine ⟨sym_rows R, sym_rows_perm R, sym_rows_zero R (letter G m B) ?_ bd,
    sym_rows_nonzero R _ (fun _ => row_hit G m hb _)⟩
  rintro (j|y)
  · simp [R,chain_zero]
  · apply le_trans _ (show Fintype.card (Fin (m+1)) ≤ m+1 by simp)
    rw [← Finset.card_univ]
    have eq (i : Fin d) (hi : ∑ x, R i x * letter G m B (.inr y) x ≠ 0) :
        (e i).1 = y.1 := by
      by_contra hn
      apply hi
      simp [letter,R,row,Ne.symm hn]
    refine Finset.card_le_card_of_injOn (fun i => (e i).2) (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj h
    exact e.injective (Prod.ext
      ((eq i (Finset.mem_filter.mp hi).2).trans (eq j (Finset.mem_filter.mp hj).2).symm) h)

theorem no_detects {m B d r k : ℕ} (hd : d = Fintype.card G * (m+1))
    (hb : 2 ≤ B) (bd : r*(m+1)+k < d) {limit : ℕ} (small : limit < (r+1)^(k+1)) :
    ¬ Detects (fun _ => (1:ℤ)) (letter G m B) d limit (fun _ => True) := by
  obtain ⟨f,inv,h,nz⟩ := witness G hd hb bd
  intro detect
  exact nz (detect f inv trivial (fun w hw => h w (few_of_small w (hw.trans_lt small))))

end Eto.Alphabet

#print axioms Eto.Alphabet.witness
#print axioms Eto.Alphabet.no_detects
