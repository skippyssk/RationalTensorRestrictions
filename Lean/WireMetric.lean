import LineCuts
import FourMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A sufficient condition on the positive difference of wire weights

Two 1-Lipschitz coordinates suffice if they saturate every pair at
which the demand exceeds the supply. They need not be tight elsewhere.
-/
namespace Eto.Wires
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] {x y : P → P → ℝ}

private theorem abs_id (a b : ℝ) : max |a| |b| = (|a+b|+|a-b|)/2 := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

private theorem price_max (x : P → P → ℝ) (f g : P → ℝ) :
    price x (fun i j => max |f i-f j| |g i-g j|) =
    (price x (fun i j => |(f i + g i) - (f j + g j)|) +
     price x (fun i j => |(f i - g i) - (f j - g j)|))/2 := by
  unfold price
  simp only [← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [abs_id,show f i - f j + (g i - g j) = f i + g i - (f j + g j) by ring,
    show f i - f j - (g i - g j) = f i - g i - (f j - g j) by ring]
  ring

theorem saturated (cuts : ∀ S, price x (cut S) ≤ price y (cut S))
    (d : P → P → ℝ) (f g : P → ℝ)
    (short : ∀ i j, max |f i-f j| |g i-g j| ≤ d i j)
    (tight : ∀ i j, y i j < x i j → max |f i-f j| |g i-g j| = d i j) :
    price x d ≤ price y d := by
  let m := fun i j => max |f i-f j| |g i-g j|
  have hm : price x m ≤ price y m := by
    unfold m
    rw [price_max,price_max]
    exact div_le_div_of_nonneg_right (add_le_add
      (line cuts (fun i => f i + g i)) (line cuts (fun i => f i - g i))) (by norm_num)
  have le : price x d - price y d ≤ price x m - price y m := by
    simp only [price, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : y i j < x i j
    · rw [show m i j = d i j from tight i j h]
    · rw [← sub_mul,← sub_mul]
      exact mul_le_mul_of_nonpos_left (short i j) (sub_nonpos.mpr (le_of_not_gt h))
  exact sub_nonpos.mp (le.trans (sub_nonpos.mpr hm))

omit [Fintype P] in
private theorem short_dist {d : P → P → ℝ} (hs : ∀ i j,d i j = d j i)
    (ht : ∀ i j k,d i k ≤ d i j + d j k) (a i j : P) : |d a i - d a j| ≤ d i j := by
  rw [abs_le]
  constructor <;> linarith [ht a j i,ht a i j,hs j i]

theorem two_hubs (cuts : ∀ S, price x (cut S) ≤ price y (cut S))
    (d : P → P → ℝ) (hz : ∀ i,d i i = 0) (hs : ∀ i j,d i j = d j i)
    (ht : ∀ i j k,d i k ≤ d i j + d j k) (a b : P)
    (hub : ∀ i j, y i j < x i j → i=a ∨ j=a ∨ i=b ∨ j=b) :
    price x d ≤ price y d := by
  have h (i j) := max_le (short_dist hs ht a i j) (short_dist hs ht b i j)
  refine saturated cuts d (d a) (d b) h ?_
  intro i j he
  apply le_antisymm (h i j)
  have nn : 0 ≤ d i j := by linarith [ht i j i,hs j i,hz i]
  rcases hub i j he with h|h|h|h <;> subst_vars
  · exact le_max_of_le_left (by simp [hz, abs_of_nonneg nn])
  · exact le_max_of_le_left (by rw [hz,sub_zero,hs]; exact le_abs_self _)
  · exact le_max_of_le_right (by simp [hz, abs_of_nonneg nn])
  · exact le_max_of_le_right (by rw [hz,sub_zero,hs]; exact le_abs_self _)

theorem four_sites (cuts : ∀ S, price x (cut S) ≤ price y (cut S))
    (d : P → P → ℝ) (hz : ∀ i,d i i = 0) (hs : ∀ i j,d i j = d j i)
    (ht : ∀ i j k,d i k ≤ d i j + d j k) (a b c e : P)
    (small : ∀ i j, y i j < x i j →
       i ∈ ({a,b,c,e} : Set P) ∧ j ∈ ({a,b,c,e} : Set P)) :
    price x d ≤ price y d := by
  obtain ⟨f,g,short,tight⟩ := four_map d hz hs ht a b c e
  exact saturated cuts d f g short (fun i j h =>
    tight i (small i j h).1 j (small i j h).2)

end
end Eto.Wires
