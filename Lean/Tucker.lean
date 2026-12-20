import FlatRank

/-!
# Rational Tucker factorization

The rank bounds on the one-site flattenings give a linear map through
each prescribed alphabet that acts as the identity on its column space.
Applying the maps on all sites preserves the tensor. Their inner factors
contract against the tensor to give the core.
-/

namespace Eto.Incidence
noncomputable section
open LinearMap Finset

private theorem mat_project {D E C : Type} [Fintype D] [Fintype E] [Fintype C]
    (M : Matrix D E ℚ) (h : M.rank ≤ Fintype.card C) :
    ∃ (A : Matrix D C ℚ) (B : Matrix C D ℚ), A * B * M = M := by
  classical
  let f := M.mulVecLin
  have hle : Module.finrank ℚ f.range ≤ Module.finrank ℚ (C → ℚ) := by
    rw [Module.finrank_pi]
    exact h
  obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp hle
  obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective (ker_eq_bot.mpr he)
  obtain ⟨r,hr⟩ := f.range.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr f.range.injective_subtype)
  let u := f.range.subtype ∘ₗ l
  let v := e ∘ₗ r
  refine ⟨toMatrix' u,toMatrix' v,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    Matrix.toLin'_apply']
  apply LinearMap.ext
  intro x
  have sub : f.range.subtype (f.rangeRestrict x) = f x := rfl
  change f.range.subtype ((l ∘ₗ e) (r (f x))) = f x
  rw [hl, ← sub]
  change f.range.subtype ((r ∘ₗ f.range.subtype) (f.rangeRestrict x)) = _
  rw [hr]
  rfl

variable {P : Type} [Fintype P] [DecidableEq P] {I K : P → Type}
    [∀ p, Fintype (I p)]

private def singleIndex (I : P → Type) (p : P) : Label I {p} ≃ I p :=
  Equiv.piUnique (fun i : ↥({p} : Finset P) => I i.val)

theorem singleton_rank_bound (x : (∀ p,I p) → ℚ) (p : P) :
    (flatten {p} x).rank ≤ Fintype.card (I p) :=
  (flatten {p} x).rank_le_card_height.trans_eq (Fintype.card_congr (singleIndex I p))

private theorem local_project {C : Type} [Fintype C] (x : (∀ p,I p) → ℚ) (p : P)
    (h : (flatten {p} x).rank ≤ Fintype.card C) :
    ∃ (A : I p → C → ℚ) (B : C → I p → ℚ), ∀ a, x a =
      ∑ i, x (Function.update a p i) * ∑ k, A (a p) k * B k i := by
  let e := singleIndex I p
  obtain ⟨A,B,he⟩ := mat_project (flatten {p} x) h
  refine ⟨fun i k => A (e.symm i) k, fun k i => B k (e.symm i),fun a => ?_⟩
  let t : Label I ({p} : Finset P)ᶜ := fun q => a q.val
  have eq (i : I p) : flatten {p} x (e.symm i) t = x (Function.update a p i) := by
    have left : e.symm i = fun q : ↥({p} : Finset P) => Function.update a p i q.val := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (Function.update_self p i a).symm
    have right : t = fun q : ↥(({p} : Finset P)ᶜ) => Function.update a p i q.val := by
      funext q
      exact (Function.update_of_ne (Finset.notMem_singleton.mp
        (Finset.mem_compl.mp q.property)) i a).symm
    rw [left,right,flatten_entry]
  have ev := congrArg (fun N => N (e.symm (a p)) t) he.symm
  change flatten {p} x (e.symm (a p)) t = (A * B * flatten {p} x) (e.symm (a p)) t at ev
  rw [eq, Function.update_eq_self, Matrix.mul_apply] at ev
  rw [ev, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq, Matrix.mul_apply, mul_comm]

theorem all_project (x : (∀ p,I p) → ℚ) (L : ∀ p,I p → I p → ℚ)
    (fix : ∀ p a, x a = ∑ i, x (Function.update a p i) * L p (a p) i) (a : ∀ p,I p) :
    x a = ∑ b : ∀ p,I p, x b * ∏ p, L p (a p) (b p) := by
  classical
  let T (S : Finset P) (p : P) (i j : I p) :=
    if p ∈ S then L p i j else if i = j then 1 else 0
  have aux (S : Finset P) (a : ∀ p,I p) :
      x a = ∑ b : ∀ p,I p, x b * ∏ p, T S p (a p) (b p) := by
    induction S using Finset.induction_on generalizing a with
    | empty =>
      simp [T,Fintype.prod_ite_zero,← funext_iff]
    | @insert p S hp ih =>
      calc
        x a = ∑ i, x (Function.update a p i) * L p (a p) i := fix p a
        _ = ∑ i, (∑ b : ∀ q,I q, x b *
            ∏ q, T S q (Function.update a p i q) (b q)) * L p (a p) i := by
          exact sum_congr rfl fun i _ => congrArg (· * L p (a p) i) (ih _)
        _ = _ := by
          simp only [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          have rest (i : I p) :
              (∏ q ∈ univ.erase p, T S q (Function.update a p i q) (b q)) =
              ∏ q ∈ univ.erase p, T (insert p S) q (a q) (b q) := by
            refine prod_congr rfl fun q hq => ?_
            have hne := (mem_erase.mp hq).1
            simp [T,hne]
          rw [sum_eq_single (b p)]
          · rw [← mul_prod_erase univ _ (mem_univ p), rest,
              ← mul_prod_erase univ (fun q => T (insert p S) q (a q) (b q)) (mem_univ p)]
            simp only [Function.update_self, T, hp, ite_false, ite_true, mem_insert_self, one_mul]
            rw [mul_assoc, mul_comm _ (L p (a p) (b p))]
          · intro i _ hi
            rw [← mul_prod_erase univ _ (mem_univ p)]
            simp [T,hp,hi]
          · simp
  simpa [T] using aux univ a

/-- Simultaneous finite Tucker factorization through prescribed alphabets.
The core may be an arbitrary rational tensor on the product of those alphabets. -/
theorem tucker [∀ p,Fintype (K p)] (x : (∀ p,I p) → ℚ)
    (h : ∀ p, (flatten {p} x).rank ≤ Fintype.card (K p)) :
    ∃ (A : ∀ p,I p → K p → ℚ) (d : (∀ p,K p) → ℚ),
      ∀ a, x a = ∑ z, d z * ∏ p, A p (a p) (z p) := by
  choose A B hfix using fun p => local_project x p (h p)
  let L (p : P) (i j : I p) := ∑ k, A p i k * B p k j
  refine ⟨A,fun z => ∑ b : ∀ p,I p, x b * ∏ p, B p (z p) (b p),fun a => ?_⟩
  rw [all_project x L hfix a]
  simp only [L,Fintype.prod_sum,prod_mul_distrib,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun b _ =>
    (congrArg (x b * ·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm

end
end Eto.Incidence

#print axioms Eto.Incidence.singleton_rank_bound
#print axioms Eto.Incidence.tucker
