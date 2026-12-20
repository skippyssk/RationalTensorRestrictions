import Result
import Project
import BlockForget
import BlockLift

/-!
# The number-field converse for rational tensors

ADL permits a different coarsening for every summand, all integral maps
over the number field, independent dyadic scalar denominators and an
arbitrary integral high-error multiplier. The inputs are rational tensors
with independent nonzero rational clearings.
-/
namespace Eto
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.RankCircuits.Modular

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
variable {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
variable {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

/-- From the full blocked comparison to the native modular comparison. -/
theorem ADL.comparison {K : Type} [Field K] [NumberField K] (h : ADL K t u) :
    Comparison (cart I) (fun i => (t i : ℚ)) (cart J) (fun j => (u j : ℚ)) :=
  h.globalTest.comparison

theorem matrix_iff_adl (K : Type) [Field K] [NumberField K]
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j) :
    Dyadic x y ↔ ADL K t u :=
  ⟨fun h => (matrix_to_concrete K ha hb hx hy h).adl,
    fun h => (matrix_iff_cleared ha hb hx hy).mpr (comparison_blocked h.comparison)⟩

/-- The more rigid integer witnesses can always be recovered. -/
theorem adl_iff_concrete (K : Type) [Field K] [NumberField K] :
    ADL K t u ↔ Concrete K t u :=
  ⟨fun h => ((comparison_blocked h.comparison).adelic K).concrete, Concrete.adl⟩

theorem adl_field_independence (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] : ADL K t u ↔ ADL L t u :=
  ⟨fun h => ((comparison_blocked h.comparison).adelic L).concrete.adl,
    fun h => ((comparison_blocked h.comparison).adelic K).concrete.adl⟩

theorem global_iff_adl (K : Type) [Field K] [NumberField K] :
    GlobalTest K t u ↔ ADL K t u :=
  ⟨fun h => ((comparison_blocked h.comparison).adelic K).concrete.adl, ADL.globalTest⟩

/-- A single number field suffices. Clear denominators before the tests. -/
theorem unrestricted_B2 (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) :
    Dyadic x y ↔
    ∃ (a b : ℕ) (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ),
      0 < a ∧ 0 < b ∧ (∀ i, x i * a = t i) ∧ (∀ j, y j * b = u j) ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K), ADL K t u := by
  constructor
  · intro h
    obtain ⟨a,b,T,U,ha,hb,hx,hy,w⟩ := concrete_all_fields h
    exact ⟨a,b,T,U,ha,hb,hx,hy,ℚ,inferInstance,inferInstance,(w ℚ).adl⟩
  · rintro ⟨a,b,T,U,ha,hb,hx,hy,K,_,_,h⟩
    exact (matrix_iff_adl K (by positivity) (by positivity) hx hy).mpr h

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
#print axioms Eto.Field.coordinates
#print axioms Eto.Field.coord_small
#print axioms Eto.Field.projected_error
#print axioms Eto.Field.project_product
#print axioms Eto.Field.project_term
#print axioms Eto.Field.projected_identity
#print axioms Eto.Field.room
#print axioms Eto.Field.fixed_size
#print axioms Eto.Field.term_pure
#print axioms Eto.Tiling.eval_global
#print axioms Eto.Concrete.adl
#print axioms Eto.ADL.globalTest
#print axioms Eto.GlobalTest.comparison
#print axioms Eto.ADL.comparison
#print axioms Eto.matrix_iff_adl
#print axioms Eto.adl_iff_concrete
#print axioms Eto.adl_field_independence
#print axioms Eto.global_iff_adl
#print axioms Eto.unrestricted_B2
