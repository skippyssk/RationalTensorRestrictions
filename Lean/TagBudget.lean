import MethodTypes
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Tag costs on a common empirical type

The cut can be selected after fixing the word. Its cost and the logarithm
of the type-class size fit in the same budget. Even summing normalized
costs with a different cut for every word incurs only one polynomial.
-/

namespace Eto.Cycle
open Eto.Gibbs Eto.Support Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {n : ℕ}

private theorem normalized (A : I → ℝ) (S : ℝ)
    (budget : ∑ i, Real.exp (A i) ≤ Real.exp S) :
    ∑ i, Real.exp (A i - S) ≤ 1 := by
  simp only [Real.exp_sub,← sum_div]
  exact (div_le_one (Real.exp_pos S)).mpr budget

/-- The entropy term is paid for by the exponential slack. -/
theorem tag_entropy (A : I → ℝ) (S : ℝ)
    (budget : ∑ i, Real.exp (A i) ≤ Real.exp S)
    (h : I → ℝ) (hh : ∀ i, 0 ≤ h i) (sh : ∑ i, h i = 1) :
    entropy h + ∑ i, h i * A i ≤ S := by
  have e : marg h id = h := by
    ext i
    simp [marg, sum_filter]
  have g := marginal (fun i => Real.exp (A i - S)) id h
    (fun _ => (Real.exp_pos _).le) (normalized A S budget) hh sh (fun _ _ => Real.exp_pos _)
  simp only [e,id,Real.log_exp,neg_sub,mul_sub,sum_sub_distrib,← sum_mul,sh,one_mul] at g
  exact (le_sub_iff_add_le.mp g)

def typeClass (w : Fin n → I) : Finset (Fin n → I) :=
  univ.filter fun v => freq v = freq w

/-- The same empirical law determines the sum of any additive cost. -/
theorem empirical_cost (A : I → ℝ) (w : Fin n → I) :
    (n:ℝ) * ∑ i, freq w i * A i = ∑ t, A (w t) := by
  by_cases h : n = 0
  · subst n
    simp
  rw [freq_eq_marg,marg_sum,← mul_sum,← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast h),one_mul]

theorem empirical_bound (A : I → ℝ) (S : ℝ)
    (budget : ∑ i, Real.exp (A i) ≤ Real.exp S) (w : Fin n → I) :
    (n:ℝ) * entropy (freq w) + ∑ t, A (w t) ≤ n * S := by
  by_cases h : n = 0
  · subst n
    simp
  rw [← empirical_cost,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (tag_entropy A S budget _ (freq_nonneg w) (sum_freq w (Nat.pos_of_ne_zero h))) (Nat.cast_nonneg n)

/-- Every word of a type has probability exp(-n H) under its empirical law. -/
theorem type_card (w : Fin n → I) :
    Real.log ((typeClass w).card : ℝ) ≤ n * entropy (freq w) := by
  have pos : 0 < (typeClass w).card :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [Real.log_le_iff_le_exp (by positivity), ← div_le_one (Real.exp_pos _),
    div_eq_mul_inv, ← Real.exp_neg, ← nsmul_eq_mul, ← sum_const]
  by_cases h : n = 0
  · subst n
    simp [typeClass]
    exact (card_filter_le _ _).trans (by simp)
  have hn := Nat.pos_of_ne_zero h
  have total : ∑ v : Fin n → I, ∏ t, freq w (v t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => freq w i)]
    simp [sum_freq w hn]
  apply le_trans _ total.le
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (typeClass w))
    (fun v _ _ => prod_nonneg (fun t _ => freq_nonneg w (v t))))
  refine sum_le_sum fun v hv => ?_
  rw [← (mem_filter.mp hv).2,exp_empirical v hn]

/-- One cut bound for one whole type class. -/
theorem word_cost (A : I → ℝ) (S : ℝ)
    (budget : ∑ i, Real.exp (A i) ≤ Real.exp S) (w : Fin n → I) :
    Real.log ((typeClass w).card : ℝ) + ∑ t, A (w t) ≤ n*S :=
  (add_le_add_left (type_card w) _).trans (empirical_bound A S budget w)

/-- The number of empirical laws is polynomial independently of the cuts. -/
theorem type_count (I : Type) [Fintype I] (n : ℕ) :
    (univ.image (fun w : Fin n → I => freq w)).card ≤ (n+1)^Fintype.card I := by
  let decode (a : I → Fin (n+1)) (i : I) := ((a i).val : ℝ) / n
  have sub : (univ.image (fun w : Fin n → I => freq w)) ⊆ univ.image decode := by
    intro p hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hp
    let counts (i : I) : Fin (n+1) := ⟨(univ.filter (fun t => w t = i)).card,
      Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩
    exact mem_image.mpr ⟨counts,mem_univ _,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

/-- All cuts use the same word partition. The index family can be infinite. -/
theorem simultaneous (A : C → I → ℝ) (S : C → ℝ)
    (budget : ∀ c, ∑ i, Real.exp (A c i) ≤ Real.exp (S c)) (n : ℕ) :
    (univ.image (fun w : Fin n → I => freq w)).card ≤ (n+1)^Fintype.card I ∧
    ∀ w : Fin n → I, ∀ c, Real.log ((typeClass w).card : ℝ) + ∑ t, A c (w t) ≤ n * S c :=
  ⟨type_count I n,fun w c => word_cost _ _ (budget c) w⟩

/-- The selected cut can depend on the full word, with a single polynomial
factor in the sum over all words. -/
theorem pooled (A : C → I → ℝ) (S : C → ℝ)
    (budget : ∀ c, ∑ i, Real.exp (A c i) ≤ Real.exp (S c))
    (chooseCut : (Fin n → I) → C) :
    ∑ w, Real.exp ((∑ t, A (chooseCut w) (w t)) - n * S (chooseCut w)) ≤
       (((n+1)^Fintype.card I : ℕ) : ℝ) := by
  by_cases h : n = 0
  · subst n
    simp
  apply le_trans _ (type_mass I (Nat.pos_of_ne_zero h))
  refine sum_le_sum fun w _ => Real.exp_le_exp.mpr ?_
  linarith only [empirical_bound _ _ (budget (chooseCut w)) w]

/-- Normalized exponential budgets also hold for a probability mixture of cuts. -/
theorem mixture [Fintype C] (A : C → I → ℝ) (S : C → ℝ)
    (budget : ∀ c, ∑ i, Real.exp (A c i) ≤ Real.exp (S c))
    (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (sp : ∑ c, p c = 1) :
    ∑ i, Real.exp (∑ c, p c * (A c i - S c)) ≤ 1 := by
  calc
    _ ≤ ∑ i, ∑ c, p c * Real.exp (A c i - S c) :=
      sum_le_sum fun i _ =>
        convexOn_exp.map_sum_le (p := fun c => A c i - S c) (fun c _ => hp c)
          sp (fun _ _ => Set.mem_univ _)
    _ ≤ ∑ c, p c := by
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (hp c) (normalized _ _ (budget c))
    _ = 1 := sp

/-- The divided-cost form directly supplies the hypothesis of
`Eto.Cycle.transfer` when the total cut weight is at least one. -/
theorem scaled_mixture [Fintype C] (A : C → I → ℝ) (S : C → ℝ)
    (budget : ∀ c, ∑ i, Real.exp (A c i) ≤ Real.exp (S c))
    (a : C → ℝ) (ha : ∀ c, 0 ≤ a c) {h : ℝ} (mass : ∑ c, a c = h) (hh : 0 < h) :
    ∑ i, Real.exp (((∑ c, a c * A c i) - ∑ c, a c * S c) / h) ≤ 1 := by
  have unit : ∑ c, a c / h = 1 := by rw [← sum_div,mass,div_self hh.ne']
  apply le_trans _ (mixture A S budget (fun c => a c / h)
    (fun c => div_nonneg (ha c) hh.le) unit)
  refine sum_le_sum fun i _ => le_of_eq (congrArg Real.exp ?_)
  simp only [← sum_sub_distrib,sum_div,div_mul_eq_mul_div,mul_sub,sub_div]

end
end Eto.Cycle
