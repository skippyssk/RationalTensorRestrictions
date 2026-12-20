import ExactOne
import SiteInverse

/-!
# Chaining exact rational restrictions

A pair of summands gives one summand of the composite, formed by
ordinary matrix multiplication on each site. The two copy rates add.
No positivity or nonzero condition is needed for composition.
-/

namespace Eto.ExactRestriction
open Filter

variable {P : Type} [Fintype P] [DecidableEq P] {I J K : P → Type}
  [∀ p,Fintype (J p)] [∀ p,Fintype (K p)]

theorem trans {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ} {z : (∀ p,K p) → ℚ}
    (h : ExactRestriction x y) (g : ExactRestriction y z) : ExactRestriction x z := by
  intro ε he
  filter_upwards [h (ε/2) (half_pos he),g (ε/2) (half_pos he)] with n hn gn
  obtain ⟨U,fu,M,cm,hm⟩ := hn
  obtain ⟨V,fv,N,cn,hn⟩ := gn
  let L (j : U × V) (p : P) (a : Fin n → I p) (c : Fin n → K p) :=
    ∑ b, M j.1 p a b * N j.2 p b c
  refine ⟨U × V,inferInstance,L,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    calc
      _ ≤ Real.exp (ε/2*n) * Real.exp (ε/2*n) :=
        mul_le_mul cm cn (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add,← add_mul,add_halves]
  intro a
  rw [hm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hn,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [L,Fintype.prod_sum,Finset.prod_mul_distrib,Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) p => J p)) _ _ fun b => ?_
  rw [mul_assoc]
  rfl

theorem scale_iff [Nonempty P] (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ)
    {c d : ℚ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ExactRestriction x y ↔ ExactRestriction (c • x) (d • y) :=
  Tensor.Arrays.rescale_iff x y hc hd

end Eto.ExactRestriction

#print axioms Eto.ExactRestriction.trans
#print axioms Eto.ExactRestriction.scale_iff
