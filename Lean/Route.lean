import CompactLaw
import TagBudget

/-!
# From a routed lower bound to a single tag law

If every empirical law violates a cut, assign each word to a violated
cut. The mass on each resulting fiber is bounded using the same
polynomial estimate, regardless of the number of different cuts.
-/

namespace Eto.Angle
open Eto.Gibbs Eto.Support Filter Finset
open scoped Classical

variable {T C : Type} [Fintype T]

def Route (B : C → T → ℝ) (R : C → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ f : (Fin n → T) → C, ∃ c, Real.exp ((n:ℝ) * (R c - ε)) ≤
    ∑ w : Fin n → T with f w = c, Real.exp (∑ i, B c (w i))

theorem route_of_dec [DecidableEq C] {B : C → T → ℝ} {R : C → ℝ} {n : ℕ} {ε : ℝ}
    (h : ∀ f : (Fin n → T) → C, ∃ c, Real.exp ((n:ℝ) * (R c - ε)) ≤
      ∑ w : Fin n → T with f w = c, Real.exp (∑ i, B c (w i))) :
    Route B R n ε := by
  intro f
  obtain ⟨c,hc⟩ := h f
  refine ⟨c,hc.trans (le_of_eq ?_)⟩
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

/-- At a single power one word works for every cut, provided the
slack pays the logarithm of the type count. -/
theorem empirical_route (B : C → T → ℝ) (R : C → ℝ)
    {n : ℕ} {δ ε : ℝ} (hn : 0 < n) (route : Route B R n δ)
    (cost : Real.log (((n+1)^Fintype.card T : ℕ) : ℝ) < (ε-δ)*n) :
    ∃ w : Fin n → T, ∀ c,
      R c ≤ entropy (freq w) + (∑ i, freq w i * B c i) + ε := by
  by_contra! bad
  choose f hf using bad
  obtain ⟨c,hc⟩ := route f
  let U := univ.filter fun w => f w = c
  let P : ℝ := (((n+1)^Fintype.card T : ℕ) : ℝ)
  have pos : 0 < P := by unfold P; positivity
  have small : Real.exp ((n:ℝ) * (R c - ε)) * P < Real.exp ((n:ℝ) * (R c - δ)) := by
    conv_lhs => rhs; rw [← Real.exp_log pos]
    rw [← Real.exp_add,Real.exp_lt_exp]
    change Real.log P < _ at cost
    linarith
  apply small.not_ge
  apply hc.trans
  calc
    _ ≤ ∑ w ∈ U, Real.exp ((n:ℝ)*(R c - ε)) *
        Real.exp (-(n * entropy (freq w))) := by
      refine sum_le_sum fun w hw => ?_
      have failure := hf w
      rw [(mem_filter.mp hw).2] at failure
      rw [← Real.exp_add,Real.exp_le_exp,← Cycle.empirical_cost]
      linarith only [mul_le_mul_of_nonneg_left failure.le (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun _ _ _ => (Real.exp_pos _).le)).trans (type_mass T hn)

/-- The limiting law is independent of the cut, including for an infinite
family of cuts. -/
theorem law (B : C → T → ℝ) (R : C → ℝ)
    (routes : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Route B R n ε) :
    ∃ p : T → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ c, R c ≤ entropy p + (∑ i, p i * B c i) := by
  apply close
  intro ε he
  have third : 0 < ε / 3 := by positivity
  obtain ⟨n,route,cost,hn⟩ :=
    ((routes _ third).and ((type_budget T third).and (eventually_gt_atTop 0))).exists
  have h : Real.log (((n+1)^Fintype.card T : ℕ) : ℝ) < (ε - ε/3)*n := by
    linarith only [cost,mul_pos third (Nat.cast_pos (α := ℝ) |>.mpr hn)]
  obtain ⟨w,hw⟩ := empirical_route B R hn route h
  exact ⟨freq w,freq_nonneg w,sum_freq w hn,hw⟩

end Eto.Angle
