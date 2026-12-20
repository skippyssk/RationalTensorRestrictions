import Mixed

/-!
# A sufficient price estimate for the mixed rank bound

The price estimates are assumptions, expressed in natural logarithms.
The loss may depend on the denominator rate H, but is uniform over
lengths, approximants, decompositions and positive center displacements.
-/
namespace Eto.Angle
open Filter Eto.Support

theorem spoke_of_nonneg (s x : ℝ) (h : 0 ≤ 1 - 2*s*x + s^2) :
    Real.sqrt (1 - 2*s*x + s^2) ≤ 1 - s*x + s^2/2 := by
  have a := Real.sqrt_one_add_le (x := s^2 - 2*s*x) (by linarith)
  rw [show 1 - 2*s*x + s^2 = 1 + (s^2 - 2*s*x) by ring]
  exact a.trans_eq (by ring)

theorem spoke (s x : ℝ) (hx : x^2 ≤ 1) :
    Real.sqrt (1 - 2*s*x + s^2) ≤ 1 - s*x + s^2/2 := by
  apply spoke_of_nonneg
  linarith [sq_nonneg (s-x)]

variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] {I : P → Type}

/-- The same price for the entire approximant is tested against every
decomposition. A zero rank budget cannot be used for the upper bound. -/
def PriceEstimate (t : (∀ p,I p) → ℤ) (c : ℕ) (S : C → Finset P) (R : C → ℝ) : Prop :=
  ∀ H : ℕ, ∃ A L : ℝ, 0 < A ∧ 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Z : Grid I n → ℚ), Near t c H n Z →
    ∃ price : ℝ, 2*n*A - L ≤ price ∧
      ∀ (F : C → Grid I n → ℂ) (r : C → ℕ),
        (∀ x, (Z x : ℂ) = ∑ k, F k x) → (∀ k, RectN (S k) (F k) (r k)) →
        ∀ s : ℝ, 0 < s → ∃ k, 0 < r k ∧
          price ≤ 2*n*A + n*A*s^2 + 2*s*(Real.log (r k) - n*R k) + L

theorem PriceEstimate.robust {t : (∀ p,I p) → ℤ} {c : ℕ} {S : C → Finset P} {R : C → ℝ}
    (h : PriceEstimate t c S R) : Robust t c S R := by
  intro H η hη
  obtain ⟨A,L,hA,_,event⟩ := h H
  let s := η/A
  have hs : 0 < s := div_pos hη hA
  have eq : A*s = η := mul_div_cancel₀ _ hA.ne'
  obtain ⟨N,hN⟩ := exists_nat_gt (2*L/(η*s))
  filter_upwards [event,eventually_ge_atTop N] with n hn hlarge
  intro Z hz F r sum rect
  obtain ⟨price,lo,hi⟩ := hn Z hz
  obtain ⟨k,rk,upper⟩ := hi F r sum rect s hs
  have bound : 2*L ≤ (n:ℝ)*(η*s) :=
    (div_le_iff₀ (mul_pos hη hs)).mp (hN.le.trans (Nat.cast_le.mpr hlarge))
  have quad : (n:ℝ)*A*s^2 = n*(η*s) := by rw [← eq]; ring
  rw [quad] at upper
  refine ⟨k, ?_⟩
  rw [← Real.exp_log (show 0 < (r k : ℝ) by exact_mod_cast rk), Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ hs
  linarith only [bound,lo,upper]

end Eto.Angle
