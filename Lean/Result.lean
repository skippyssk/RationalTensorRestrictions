import Extract
import Descent

/-!
# A common partition suffices for the blocked comparison

The predicate on the right of appendix_B2 uses only integer site
matrices and one common partition for every summand. See Concrete.lean.
Its witnesses satisfy the blocked conditions in ADL §A2. The converse
proved here concerns this stronger rational form of the witnesses.
-/

namespace Eto
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]

/-- For fixed integral representatives, any subfield of ℂ suffices as
the field in which errors and scalar bounds are tested. -/
theorem fixed_field_iff {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    {x : (∀ p, I p) → ℚ} {y : (∀ p, J p) → ℚ}
    {t : (∀ p, I p) → ℤ} {u : (∀ p, J p) → ℤ}
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j) :
    Dyadic x y ↔ Concrete K t u :=
  ⟨matrix_to_concrete K ha hb hx hy,fun h =>
    (matrix_iff_cleared ha hb hx hy).mpr (h.adelic.blocked σ)⟩

/-- The forward implication supplies the missing inclusion of Eto B.2.
One choice of representatives works over all number fields. No
assumption that the entries are nonzero, integral or dyadic is made. -/
theorem appendix_B2 (x : (∀ p, I p) → ℚ) (y : (∀ p, J p) → ℚ) :
    Dyadic x y ↔
    ∃ (a b : ℕ) (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ),
      0 < a ∧ 0 < b ∧ (∀ i, x i * a = t i) ∧ (∀ j, y j * b = u j) ∧
      ∀ (K : Type) [Field K] [CharZero K], Concrete K t u := by
  refine ⟨concrete_all_fields,?_⟩
  rintro ⟨a,b,t,u,ha,hb,hx,hy,h⟩
  exact (fixed_field_iff (Rat.castHom ℂ) (by positivity) (by positivity) hx hy).mpr (h ℚ)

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
#print axioms Eto.concrete_all_fields
#print axioms Eto.Palette.matrices
#print axioms Eto.Adelic.concrete
#print axioms Eto.matrix_to_concrete
#print axioms Eto.contract_res
#print axioms Eto.Concrete.adelic
#print axioms Eto.Adelic.blocked
#print axioms Eto.adelic_iff_blocked
#print axioms Eto.fixed_field_iff
#print axioms Eto.appendix_B2
