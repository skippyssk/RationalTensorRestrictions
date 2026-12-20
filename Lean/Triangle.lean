import TriCompare
import TriGap

/-!
# The two overlapping projections of matrix multiplication

The same output law violates both putative lossless bounds for any
input law. The modular comparison is witnessed by an exact restriction.
-/
namespace Eto.Triangle
open Eto.Joint
open scoped Classical

theorem tri_power (n : ℕ) (x : Fin 3 → Side n) :
    tri (Bit n) x = ∏ i : Fin n, tri (Fin 2) (fun p => ((x p).1 i,(x p).2 i)) := by
  simp only [tri,Fintype.prod_ite_zero,funext_iff,forall_and,Finset.prod_const_one]

theorem diag_power (n : ℕ) (x : Fin 3 → Fin n → Fin 7) :
    diag (Fin n → Fin 7) x = ∏ i : Fin n, diag (Fin 7) (fun p => x p i) := by
  simp only [diag,Fintype.prod_ite_zero,funext_iff,forall_and,Finset.prod_const_one]

theorem same_iff (x : Triple (Fin 7)) :
    Same x ↔ diag (Fin 7) ![x.1,x.2.1,x.2.2] ≠ 0 := by
  have aux (p : Prop) [Decidable p] : p ↔ (if p then (1:ℚ) else 0) ≠ 0 := by
    by_cases h : p <;> simp [h]
  exact aux (x.1 = x.2.1 ∧ x.2.1 = x.2.2)

theorem obstruction (n : ℕ) (hn : 0 < n) {ε : ℝ} (small : ε < gap) :
    OneStep (I := fun _ : Fin 3 => Side n) (J := fun _ : Fin 3 => Fin n → Fin 7)
      (tri (Bit n)) (diag (Fin n → Fin 7)) ∧
    Dyadic (I := fun _ : Fin 3 => Side n) (J := fun _ : Fin 3 => Fin n → Fin 7)
      (tri (Bit n)) (diag (Fin n → Fin 7)) ∧
    ∀ A B C : Matrix (Side n) (Side n) ℚ,
      A.rank = Fintype.card (Side n) → B.rank = Fintype.card (Side n) →
      C.rank = Fintype.card (Side n) →
      ∃ h, Law h (live (change A B C)) ∧
        ∀ q : Triple (Fin 7) → ℝ, Law q Same →
          n * H q ab + n * ε < H h ab ∧
          n * H q bc + n * ε < H h bc :=
  ⟨exact_seven n,dyadic_seven n,fun A B C ha hb hc => overlap_gap A B C ha hb hc hn small⟩

end Eto.Triangle

#print axioms Eto.Triangle.seven
#print axioms Eto.Triangle.exact_seven
#print axioms Eto.Triangle.dyadic_seven
#print axioms Eto.Triangle.change_tri
#print axioms Eto.Triangle.tri_power
#print axioms Eto.Triangle.diag_power
#print axioms Eto.Triangle.same_iff
#print axioms Eto.Triangle.slice_rank
#print axioms Eto.Triangle.matching
#print axioms Eto.Triangle.two_views
#print axioms Eto.Triangle.two_pairs
#print axioms Eto.Triangle.diagonal_cap
#print axioms Eto.Triangle.both
#print axioms Eto.Triangle.card_count
#print axioms Eto.Triangle.gap_pos
#print axioms Eto.Triangle.pair_entropy
#print axioms Eto.Triangle.overlap_gap
#print axioms Eto.Triangle.no_witness
#print axioms Eto.Triangle.obstruction
