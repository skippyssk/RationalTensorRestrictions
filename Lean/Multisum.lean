import Mobius

/-! Expand the local sums, indexing the resulting choices by site first. -/

namespace Eto.PermTest
open Finset

theorem expand {P X : Type} [Fintype P] [DecidableEq P] [Fintype X] {d : ℕ}
    (A : Fin d → X → ℤ) (B : P → Fin d → X → Fin d → ℤ) :
    ∏ i, (∑ z, A i z * ∏ p, (∑ j, B p i z j)) =
      ∑ g : P → Fin d → Fin d, ∑ z : Fin d → X,
        (∏ i, A i (z i)) * ∏ p, ∏ i, B p i (z i) (g p i) := by
  rw [Fintype.prod_sum,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib,prod_comm (s := univ) (t := univ),← mul_sum]
  simp_rw [Fintype.prod_sum]

end Eto.PermTest

#print axioms Eto.PermTest.expand
