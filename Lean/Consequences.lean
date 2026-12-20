import Region
import Uniform
import Conditional
import Hub
import PriceGap
import FieldResult

/-! # Direct consequences for rational arrays and number-field comparisons -/
namespace Eto
open Eto.Incidence Eto.Joint Eto.Gibbs Filter
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J A : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] [∀ p,Fintype (A p)]
    {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] (S : G → Finset P)
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {F : Type} [Field F] [NumberField F]

theorem rational_regions (h : Dyadic x y)
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ i, x i * a = t i) (hy : ∀ j, y j * b = u j)
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ j, (u j : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (j p))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, RegionWitness S t Y ε n :=
  regions S (dyadic_iff_comparison.mpr (((matrix_iff_cleared ha hb hx hy).mp h).comparison))
    Y V hu he

theorem ADL.all_groups (h : ADL F t u)
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ j, (u j : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (j p))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (b : RowList S I n)
        (K : (∀ g, GroupWord S I n g) → (∀ p,A p) → ℝ),
      (∀ g i d, |b g i d| ≤ 1) ∧
      (∀ g, LinearIndependent ℚ (fun i d => (b g i d : ℚ))) ∧
      Channel (fun e => score S t b e ≠ 0) (fun a => Y a ≠ 0) K ∧
      ∀ h, Law h (fun e => score S t b e ≠ 0) →
        Law (push K h) (fun a => Y a ≠ 0) ∧
        ∀ g, H h (fun e => e g) ≤ n * H (push K h) (fun a (p : ↥(S g)) => a p.val)
          + n * (penalty S I g + ε) := by
  filter_upwards [regions S (dyadic_iff_comparison.mpr h.comparison) Y V hu he] with n hw
  obtain ⟨b,K,hb,li,w⟩ := hw
  exact ⟨b,K,hb,li,w.1,fun _ hh => ⟨w.1.law hh,w.bound hh⟩⟩

theorem ADL.hub (h : ADL F t u) (c : P) (full : Hub.Full c (fun j => (u j : ℚ))) :
    OneStep (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) :=
  Hub.one c full (dyadic_iff_comparison.mpr h.comparison)

omit [Nonempty G] in
theorem ADL.crossing {T : Type} [Fintype T] (h : ADL F t u)
    {c : ℕ} (hc : 0 < c) (R : G → ℝ) (hp : Angle.PriceEstimate t c S R)
    (Y : T → (∀ p,J p) → ℂ) (hu : ∀ j, (u j : ℂ) = ∑ i, Y i j)
    (r : G → T → ℕ) (sep : ∀ k i, Angle.Rect (S k) (Y i) (r k i))
    (B : G → T → ℝ) (hb : ∀ k i, (r k i : ℝ) ≤ Real.exp (B k i)) :
    ∃ p : T → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ k, R k ≤ entropy p + ∑ i, p i * B k i :=
  Angle.entropy_of_robust (dyadic_iff_comparison.mpr h.comparison) c hc S R
    hp.robust Y hu r sep B hb

end
end Eto
