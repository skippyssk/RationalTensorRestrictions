import Empirical
import TypeBudget

/-!
# A code length assigned to each word by its empirical entropy

For each empirical law the products of the one-letter probabilities
sum to at most one over its own type class. There are at most
(n + 1) ^ |A| classes. Rounding and accounting for that polynomial
therefore cost an arbitrarily small rate.
-/

namespace Eto.Support
open Filter Eto.Gibbs
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {n : ℕ}

private theorem length_eq (w : Fin n → A) (hn : 0 < n) :
    (n : ℝ) * entropy (freq w) = ∑ i, -Real.log (freq w (w i)) := by
  have eq := marg_sum (fun _ : Fin n => (n : ℝ)⁻¹) w (fun a => -Real.log (freq w a))
  rw [← freq_eq_marg, ← Finset.mul_sum] at eq
  unfold entropy
  simp only [mul_neg,neg_mul,Finset.sum_neg_distrib] at eq ⊢
  rw [neg_inj.mp eq]
  have hp : (n : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem exp_empirical (w : Fin n → A) (hn : 0 < n) :
    Real.exp (-(n * entropy (freq w))) = ∏ i, freq w (w i) := by
  rw [length_eq w hn, Finset.sum_neg_distrib, neg_neg,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => Real.exp_log ?_
  have pos : 0 < (Finset.univ.filter fun k => w k = w i).card :=
    Finset.card_pos.mpr ⟨i,by simp⟩
  unfold freq
  positivity

private def typeOf (w : Fin n → A) : A → Fin (n+1) := fun a =>
  ⟨(Finset.univ.filter fun i => w i = a).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem type_mass (A : Type) [Fintype A] {n : ℕ} (hn : 0 < n) :
    (∑ w : Fin n → A, Real.exp (-(n * entropy (freq w)))) ≤
      (((n+1)^Fintype.card A : ℕ) : ℝ) := by
  rw [← Finset.sum_fiberwise Finset.univ (typeOf (n := n))]
  have one (m : A → Fin (n+1)) :
      ∑ w ∈ Finset.univ.filter (fun w => typeOf w = m),
        Real.exp (-(n * entropy (freq w))) ≤ 1 := by
    by_cases h : ∃ w, typeOf w = m
    · obtain ⟨v,rfl⟩ := h
      have eq : ∑ w : Fin n → A, ∏ i, freq v (w i) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) a => freq v a)]
        simp [sum_freq v hn]
      apply le_trans _ eq.le
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun w => typeOf w = typeOf v) Finset.univ)
        (fun w _ _ => Finset.prod_nonneg (fun i _ => freq_nonneg v (w i))))
      refine Finset.sum_le_sum fun w hw => ?_
      have same : freq w = freq v := by
        ext a
        have counts := congrArg Fin.val (congrFun (Finset.mem_filter.mp hw).2 a)
        simp only [typeOf] at counts
        rw [freq,freq,counts]
      rw [exp_empirical w hn,same]
    · push Not at h
      simp [h]
  exact (Finset.sum_le_sum fun m _ => one m).trans (by simp)

theorem type_codes (A : Type) [Fintype A] {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ r : (Fin n → A) → ℕ,
      (∑ w, Real.exp (-(r w : ℝ))) ≤ 1 ∧
      ∀ w, (r w : ℝ) ≤ n * entropy (freq w) + η*n := by
  filter_upwards [type_budget A he, eventually_gt_atTop 0] with n h hn
  have nn (w : Fin n → A) : 0 ≤ (n : ℝ) * entropy (freq w) := by
    rw [length_eq w hn]
    refine Finset.sum_nonneg fun i _ => neg_nonneg.mpr (Real.log_nonpos (freq_nonneg _ _) ?_)
    rw [← sum_freq w hn]
    exact Finset.single_le_sum (f := freq w) (fun _ _ => freq_nonneg w _) (Finset.mem_univ _)
  obtain ⟨r,hr,hc⟩ := type_ceiling _ nn (type_mass A hn)
  exact ⟨r,hr,fun w => (hc w).trans (by linarith)⟩

end
end Eto.Support
