import RingBase

/-! # A cycle contracts by summing one label per edge -/
namespace Eto.RingNet

theorem sum_wire (m : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (g : (Fin (m+1) → E × E) → ℚ) :
    (∑ b, wire m E b * g b) =
      ∑ z : Fin (m+1) → E, g (fun i => (z i,z (finRotate (m+1) i))) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin (m+1)) (fun _ => E) (fun _ => E)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  let w := fun i => z (finRotate (m+1) i)
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · change wire m E (fun i => (z i,w i)) * g (fun i => (z i,w i)) = _
    simp [wire,w]
  · intro v _ hv
    change (if ∀ i, v i = w i then (1:ℚ) else 0) * _ = 0
    rw [ite_eq_right (fun h => hv (funext h)),zero_mul]

theorem wire_iff {m : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    {I : Fin (m+1) → Type} (x : (∀ p,I p) → ℚ) :
    OneStep (J := fun _ => E × E) x (wire m E) ↔
      ∃ M : ∀ p,I p → E × E → ℚ, ∀ a, x a =
        ∑ z : Fin (m+1) → E, ∏ i, M i (a i) (z i,z (finRotate (m+1) i)) := by
  unfold OneStep
  refine exists_congr fun M => forall_congr' fun a => ?_
  rw [sum_wire m E (fun b => ∏ i, M i (a i) (b i))]

theorem wire_power {m : ℕ} {E : Type} [Fintype E] [DecidableEq E] {n : ℕ}
    (b : Fin (m+1) → (Fin n → E) × (Fin n → E)) :
    wire m (Fin n → E) b = ∏ j, wire m E (fun p => ((b p).1 j,(b p).2 j)) := by
  simp only [wire,Fintype.prod_ite_zero,Finset.prod_const_one,funext_iff]
  exact ite_congr (propext forall_comm) (fun _ => rfl) (fun _ => rfl)

end Eto.RingNet

#print axioms Eto.RingNet.sum_wire
#print axioms Eto.RingNet.wire_iff
#print axioms Eto.RingNet.wire_power
