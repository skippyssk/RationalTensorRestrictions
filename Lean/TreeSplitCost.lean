import Tree

/-! # Splitting off auxiliary edge labels

For each joint assignment of the auxiliary labels, freeze both copies of
each label in the local matrices. This gives one exact restriction of the
smaller tree for each assignment.
-/
namespace Eto.WireTree

variable {P : Type} [Fintype P] [DecidableEq P] (R : Scheme P)
    {I K L : P → Type} [∀ p,Fintype (K p)] [∀ p,Fintype (L p)]
    {x : (∀ p,I p) → ℚ}

theorem split_cost (h : OneStep x (net R (fun p => K p × L p))) :
    ∃ X : (∀ p,L p) → (∀ p,I p) → ℚ,
      (∀ w, OneStep (X w) (net R K)) ∧ ∀ a, x a = ∑ w, X w a := by
  obtain ⟨M,eq⟩ := h
  let N (w : ∀ p,L p) (p : P) (i : I p) (b : Port R K p) :=
    M p i ((b.1,w p),fun q => (b.2 q,w q.val))
  let X (w : ∀ p,L p) (a : ∀ p,I p) :=
    ∑ z : ∀ p,K p, ∏ p, N w p (a p) (plug R z p)
  refine ⟨X,fun w => exact_net R (X w) (N w) (fun _ => rfl),?_⟩
  intro a
  rw [eq,sum_net,← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow P K L).symm,
    Fintype.sum_prod_type,Finset.sum_comm]
  rfl

end Eto.WireTree
