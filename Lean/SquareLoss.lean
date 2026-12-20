import PriceGap

/-!
# Conditional obstruction for two opposed rank profiles

The geometric input remains the explicit `PriceEstimate` hypothesis.
The comparison is the dyadic order on the supplied integer arrays.
All rates here use natural logarithms.
-/
namespace Eto.Angle
open Eto.Gibbs

/-- The two cut inequalities charge opposite summands. Their average
has expected log rank L under every law on the two summands. -/
theorem binary_bound {R L : ℝ} (p : Bool → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1)
    (low : ∀ k : Bool, R ≤ entropy p + ∑ i, p i * (if i = k then 0 else 2*L)) :
    R ≤ Real.log 2 + L := by
  have budget : (∑ _ : Bool, Real.exp L) ≤ Real.exp (Real.log 2 + L) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    simp [two_mul]
  have upper := Eto.Cycle.tag_entropy (fun _ : Bool => L) _ budget p hp mass
  rw [← Finset.sum_mul,mass,one_mul] at upper
  have pair := add_le_add (low true) (low false)
  simp at pair mass
  have unit : (p true + p false) * L = L := by
    rw [show p true + p false = 1 by linarith only [mass],one_mul]
  linarith only [upper,pair,unit]

/-- Already 2^5 < 6^2 and 7/5 ≤ √2 suffice to separate the rates. -/
theorem square_gap {L : ℝ} (h : Real.log 6 ≤ L) :
    Real.log 2 + L < Real.sqrt 2 * L := by
  have hpow := Real.log_lt_log (show 0 < (2:ℝ)^5 by norm_num)
    (show (2:ℝ)^5 < 6^2 by norm_num)
  rw [Real.log_pow,Real.log_pow] at hpow
  norm_num at hpow
  have hroot : (7:ℝ)/5 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have pos : 0 ≤ L := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)).trans h
  linarith only [hpow,h,mul_le_mul_of_nonneg_right hroot pos]

theorem square_gap_nat {q : ℕ} (h : 6 ≤ q) :
    Real.log 2 + Real.log q < Real.sqrt 2 * Real.log q :=
  square_gap (Real.log_le_log (by norm_num) (by exact_mod_cast h))

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ p, Fintype (J p)] {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {c : ℕ} {S : Bool → Finset P} {R L : ℝ}

theorem square_bound (hc : 0 < c) (price : PriceEstimate t c S (fun _ => R))
    (Y : Bool → (∀ p,J p) → ℂ) (hu : ∀ y, (u y : ℂ) = ∑ i, Y i y)
    (r : Bool → Bool → ℕ) (sep : ∀ k i, Rect (S k) (Y i) (r k i))
    (hb : ∀ k i, (r k i : ℝ) ≤ Real.exp (if i = k then 0 else 2*L))
    (h : Dyadic (fun x => (t x : ℚ)) (fun y => (u y : ℚ))) :
    R ≤ Real.log 2 + L := by
  obtain ⟨p,hp,mass,low⟩ := entropy_of_robust h c hc S (fun _ => R)
    price.robust Y hu r sep (fun k i => if i = k then 0 else 2*L) hb
  exact binary_bound p hp mass low

theorem square_loss (hc : 0 < c)
    (price : PriceEstimate t c S (fun _ => Real.sqrt 2 * L))
    (Y : Bool → (∀ p,J p) → ℂ) (hu : ∀ y, (u y : ℂ) = ∑ i, Y i y)
    (r : Bool → Bool → ℕ) (sep : ∀ k i, Rect (S k) (Y i) (r k i))
    (hb : ∀ k i, (r k i : ℝ) ≤ Real.exp (if i = k then 0 else 2*L))
    (gap : Real.log 2 + L < Real.sqrt 2 * L) :
    ¬ Dyadic (fun x => (t x : ℚ)) (fun y => (u y : ℚ)) :=
  fun h => gap.not_ge (square_bound hc price Y hu r sep hb h)

theorem square_loss_nat {q : ℕ} (hq : 6 ≤ q) (hc : 0 < c)
    (price : PriceEstimate t c S (fun _ => Real.sqrt 2 * Real.log q))
    (Y : Bool → (∀ p,J p) → ℂ) (hu : ∀ y, (u y : ℂ) = ∑ i, Y i y)
    (r : Bool → Bool → ℕ) (sep : ∀ k i, Rect (S k) (Y i) (r k i))
    (hb : ∀ k i, r k i ≤ if i = k then 1 else q^2) :
    ¬ Dyadic (fun x => (t x : ℚ)) (fun y => (u y : ℚ)) := by
  apply square_loss hc price Y hu r sep _ (square_gap_nat hq)
  intro k i
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have bound := hb k i
  by_cases e : i = k
  · rw [ite_eq_left e] at bound
    rw [ite_eq_left e,Real.exp_zero]
    exact_mod_cast bound
  · rw [ite_eq_right e] at bound
    rw [ite_eq_right e,two_mul,Real.exp_add,Real.exp_log pos,← sq]
    exact_mod_cast bound

end Eto.Angle
