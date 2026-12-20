import TreeSplit

/-!
# Contraction of a tree of finite local factors

Fixing the incoming label at a vertex leaves independent assignments on
its child subtrees. We sum these assignments without choosing a default
label, so the index families may contain empty alphabets.
-/
namespace Eto.WireTree
open Eto.Incidence
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (R : Scheme P) {K : P → Type}

private theorem smaller (p q : P) (h : q ∈ R.kids p) :
    (R.below q).card < (R.below p).card :=
  Finset.card_lt_card ⟨R.sub p q h, fun sub => R.avoid p q h (sub (R.self p))⟩

private theorem closed (p i : P) (hi : i ∈ R.below p) :
    R.below i ⊆ R.below p := by
  induction p using (measure (fun a => (R.below a).card)).wf.induction with
  | h p ih =>
    by_cases e : i = p
    · rw [e]
    obtain ⟨q,hq,h⟩ := R.cover p i hi e
    exact (ih q (smaller R p q hq) h).trans (R.sub p q hq)

private def head (p : P) (z : Label K (R.below p)) : K p := z ⟨p,R.self p⟩

private def cost (F : ∀ p, Port R K p → ℚ) (p : P) (z : Label K (R.below p)) : ℚ :=
  ∏ i : ↥(R.below p), F i.val (z i, fun j =>
    z ⟨j.val,closed R p i.val i.property
      (R.sub i.val j.val j.property (R.self j.val))⟩)

private theorem splitCost (F : ∀ p, Port R K p → ℚ) (p : P) (z : Label K (R.below p)) :
    cost R F p z =
      F p ((splitLabels R K p z).1, fun q => head R q.val ((splitLabels R K p z).2 q)) *
        ∏ q, cost R F q.val ((splitLabels R K p z).2 q) := by
  unfold cost
  rw [← Equiv.prod_comp (partition R p), Fintype.prod_sum_type,
    Fintype.prod_unique, Fintype.prod_sigma]
  rfl

private theorem eliminate {Q : Type} [Fintype Q] [DecidableEq Q] {B D : Q → Type}
    [∀ q, Fintype (B q)] [∀ q, Fintype (D q)]
    (f : (∀ q,B q) → ℚ) (g : ∀ q,D q → B q) (w : ∀ q,D q → ℚ) :
    (∑ v, f v * ∏ q, ∑ z, if g q z = v q then w q z else 0) =
      ∑ z : ∀ q,D q, f (fun q => g q (z q)) * ∏ q, w q (z q) := by
  simp only [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let v := fun q => g q (z q)
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · simp [v]
  · intro u _ ne
    obtain ⟨q,nq⟩ := Function.ne_iff.mp ne.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right nq),mul_zero]

variable [DecidableEq P] [∀ p,Fintype (K p)]

private theorem message (F : ∀ p, Port R K p → ℚ) (U : ∀ p, K p → ℚ)
    (recEq : ∀ p k, U p k = ∑ z : Label K (R.kids p),
      F p (k,z) * ∏ q : ↥(R.kids p), U q.val (z q)) (p : P) :
    ∀ k, U p k = ∑ z : Label K (R.below p), if head R p z = k then cost R F p z else 0 := by
  induction p using (measure (fun a => (R.below a).card)).wf.induction with
  | h p ih =>
    intro k
    let g (q : ↥(R.kids p)) := head (K := K) R q.val
    let w (q : ↥(R.kids p)) := cost R F q.val
    have msg (q : ↥(R.kids p)) (v : K q.val) :
        U q.val v = ∑ z, if g q z = v then w q z else 0 :=
      ih q.val (smaller R p q.val q.property) v
    let H (a : K p × Forest R K p) : ℚ :=
      if a.1 = k then F p (a.1,fun q => g q (a.2 q)) * ∏ q, w q (a.2 q) else 0
    have split : (∑ z : Label K (R.below p), if head R p z = k then cost R F p z else 0) =
        ∑ a, H a := by
      refine Fintype.sum_equiv (splitLabels R K p) _ _ fun z => ?_
      rw [splitCost]
      rfl
    rw [split, Fintype.sum_prod_type, Finset.sum_comm, recEq]
    simp_rw [msg]
    rw [eliminate (fun z => F p (k,z)) g w]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [H]

/-- Summing the root message contracts every local factor exactly once. -/
theorem contract (F : ∀ p, Port R K p → ℚ) (U : ∀ p, K p → ℚ)
    (recEq : ∀ p k, U p k = ∑ z : Label K (R.kids p),
      F p (k,z) * ∏ q : ↥(R.kids p), U q.val (z q)) :
    (∑ k, U R.root k) = ∑ z : ∀ p,K p, ∏ p, F p (plug R z p) := by
  let e : ↥(R.below R.root) ≃ P := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun p => ⟨⟨p,by rw [R.top]; exact Finset.mem_univ _⟩,rfl⟩⟩
  simp_rw [message R F U recEq R.root]
  rw [Finset.sum_comm]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft K e).symm _ _ fun z => ?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← Equiv.prod_comp e]
  rfl

end
end Eto.WireTree
