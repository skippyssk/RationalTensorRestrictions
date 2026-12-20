import NativePair
import EntropyTransfer
import FieldResult

/-!
# Two consequences for Question 4.7

A restricted exact-restriction theorem, including literal price-one
deletion in NativePair, and a support inequality with arbitrary demand.
All input tensors here use integer representatives. The two-site exact
theorem also allows arbitrary rational supplies in PairRational.
-/
namespace Eto
variable {K : Type} [Field K] [NumberField K]
variable {P D : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable [Fintype D] [DecidableEq D]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    [∀ p, Fintype (A p)]

theorem ADL.pair_exact (p q : P) (hpq : p ≠ q) (f : I p → D) (g : I q → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (base : ∀ i,I i)
    (u : (∀ i,J i) → ℤ)
    (h : ADL K (PairTarget p q f g) u) :
    ExactRestriction (fun x => (PairTarget p q f g x : ℚ)) (fun y => (u y : ℚ)) :=
  Eto.pair_exact p q hpq f g hf hg base _ (dyadic_iff_comparison.mpr h.comparison)

open Support Filter

theorem ADL.entropy_transfer {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : ADL K t u)
    (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    {R : ℝ} (hR : Upper θ (fun a => Y a ≠ 0) R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, SignedBound t θ n (n*(R+ε)) :=
  Support.entropy_transfer (dyadic_iff_comparison.mpr h.comparison) θ hs hθ Y V hu hR ε he

end Eto

#print axioms Eto.Cube.cube_bound
#print axioms Eto.Cube.pivots
#print axioms Eto.Cube.flag
#print axioms Eto.Cube.flag_count
#print axioms Eto.Cube.matrix_extract
#print axioms Eto.signed_detection
#print axioms Eto.detection_of_bound
#print axioms Eto.detection
#print axioms Eto.kill
#print axioms Eto.transport_test
#print axioms Eto.integral_power_common
#print axioms Eto.integral_power
#print axioms Eto.common_power
#print axioms Eto.count_bits
#print axioms Eto.power_budget
#print axioms Eto.power_precision
#print axioms Eto.diag_test
#print axioms Eto.diag_budget
#print axioms Eto.Kraft.cumulative
#print axioms Eto.Kraft.words
#print axioms Eto.Gibbs.marginal
#print axioms Eto.Gibbs.weighted
#print axioms Eto.Gibbs.marg_freq
#print axioms Eto.Support.short_columns
#print axioms Eto.Support.card_hist
#print axioms Eto.Support.site_rows
#print axioms Eto.Support.power_expansion
#print axioms Eto.Support.image_expansion
#print axioms Eto.Support.supported
#print axioms Eto.Support.transfer
#print axioms Eto.Support.coded
#print axioms Eto.Support.type_mass
#print axioms Eto.Support.type_codes
#print axioms Eto.Support.entropy_transfer
#print axioms Eto.Support.length_transfer
#print axioms Eto.Pair.diagonal
#print axioms Eto.Pair.composed_entry
#print axioms Eto.Pair.assemble
#print axioms Eto.Pair.exact
#print axioms Eto.pair_exact
#print axioms Eto.ADL.pair_exact
#print axioms Eto.ADL.entropy_transfer
#print axioms Tensor.Actual.seed_order
#print axioms Tensor.Arrays.exact_iff_ordinary
#print axioms Tensor.Arrays.singleton_iff_exact
#print axioms Tensor.Arrays.remove_pair
#print axioms Tensor.Arrays.pair_iff
