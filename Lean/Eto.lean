import Adelic
import Aligned
import Coordinates

/-!
# Appendix B.2 for rational tensors

The dyadic local-matrix test implies the seed-respecting blocked
comparison, simultaneously at all archimedean places. The rational
witnesses obey a stronger common-partition condition. Conversely,
forgetting this strengthened block structure gives the matrix test.

The construction uses the existing OpenAI theorem Pump.punch before
passing to the asymptotic span of quotient objects.
-/
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

namespace Eto

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

/-- Coordinate form for arbitrary rational arrays. -/
theorem matrix_iff_blocked (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) :
    Dyadic x y ↔ RationalBlocked (cart I) x (cart J) y :=
  dyadic_iff_comparison.trans (rational_iff _ _ _ _)

/-- Fix the integral representatives before the test. The two scale
factors can be unrelated and need not be dyadic. -/
theorem matrix_iff_cleared {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    {t : (∀ p, I p) → ℤ} {u : (∀ p, J p) → ℤ}
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j) :
    Dyadic x y ↔ Blocked (cart I) t (cart J) u :=
  dyadic_iff_comparison.trans (cleared_iff ha hb hx hy)

/-- The requested inclusion in ADL's setting. One can use integer
kernels and dyadic rational scalars over every number field. -/
theorem matrix_to_adelic (K : Type) [Field K] [CharZero K]
    {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    {t : (∀ p, I p) → ℤ} {u : (∀ p, J p) → ℤ}
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j)
    (h : Dyadic x y) : Adelic K (cart I) t (cart J) u :=
  ((matrix_iff_cleared ha hb hx hy).mp h).adelic K

/-- Explicit nonvacuous choice of representatives before choosing K. -/
theorem all_fields {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ} (h : Dyadic x y) :
    ∃ (a b : ℕ) (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ),
      0 < a ∧ 0 < b ∧ (∀ i, x i * a = t i) ∧ (∀ j, y j * b = u j) ∧
      ∀ (K : Type) [Field K] [CharZero K], Adelic K (cart I) t (cart J) u := by
  obtain ⟨a,b,t,u,ha,hb,hx,hy,hb'⟩ := (matrix_iff_blocked x y).mp h
  exact ⟨a,b,t,u,ha,hb,hx,hy,fun K _ _ => hb'.adelic K⟩

end Eto

#print axioms Eto.matrix_to_adelic
#print axioms Eto.all_fields
#print axioms Eto.matrix_iff_blocked
#print axioms Eto.matrix_iff_cleared
#print axioms Eto.comparison_iff_blocked
#print axioms Eto.rational_iff
#print axioms Eto.cleared_iff
#print axioms Eto.comparison_blocked
#print axioms Eto.Blocked.comparison
#print axioms Eto.Blocked.adelic
#print axioms Eto.zero_blocked
#print axioms Eto.of_nonzero
#print axioms Eto.with_remainder
#print axioms Eto.supply_ne_zero
#print axioms Eto.supply_power
#print axioms Eto.expansion
#print axioms Eto.res_local
#print axioms Eto.letter_res
#print axioms Eto.tail_res
#print axioms Eto.budgets
#print axioms Eto.combined
#print axioms Eto.all_tails
#print axioms Eto.word_card
#print axioms Eto.bounded
#print axioms Eto.round_sum
#print axioms Eto.split_power
#print axioms Eto.arch_error
#print axioms Eto.arch_dyadic
#print axioms EtoB2.regroup
#print axioms EtoB2.exists_common
#print axioms Eto.dyadic_iff_comparison
#print axioms OAI.NumberTheory.EllipticRank.Star.Pump.punch
