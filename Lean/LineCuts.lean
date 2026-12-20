import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# From cut inequalities to distances on a line

Lower every occurrence of the largest value to the second largest.
The removed distances form one cut times the nonnegative gap.
-/

namespace Eto.Wires
noncomputable section
open scoped Classical

variable {P : Type}

def cut (S : Set P) (i j : P) : ℝ := if (i ∈ S ↔ j ∈ S) then 0 else 1

variable [Fintype P]

def price (x d : P → P → ℝ) : ℝ := ∑ i, ∑ j, x i j * d i j

private theorem split_price (x : P → P → ℝ) (f : P → ℝ) (m M : ℝ) (le : m ≤ M)
    (other : ∀ i, f i ≠ M → f i ≤ m) :
    price x (fun i j => |f i - f j|) =
      price x (fun i j => |min (f i) m - min (f j) m|) +
        (M - m) * price x (cut {i | f i = M}) := by
  have eq (i j : P) : |f i - f j| =
      |min (f i) m - min (f j) m| + (M - m) * cut {i | f i = M} i j := by
    simp only [cut, Set.mem_ofPred_eq]
    by_cases hi : f i = M
    · by_cases hj : f j = M
      · simp [hi,hj]
      · have hj' := other j hj
        simp only [hi,hj,min_eq_right le,min_eq_left hj',
          abs_of_nonneg (sub_nonneg.mpr (hj'.trans le)),abs_of_nonneg (sub_nonneg.mpr hj')]
        simp
    · have hi' := other i hi
      by_cases hj : f j = M
      · simp only [hi,hj,min_eq_right le,min_eq_left hi',
          abs_of_nonpos (sub_nonpos.mpr (hi'.trans le)),abs_of_nonpos (sub_nonpos.mpr hi')]
        simp
      · simp [hi,hj,min_eq_left hi',min_eq_left (other j hj)]
  simp only [price, eq, mul_add, Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- Every finite real-valued placement satisfies the price inequality
whenever all cut distances do. The two weight arrays can be signed. -/
theorem line {x y : P → P → ℝ}
    (h : ∀ S : Set P, price x (cut S) ≤ price y (cut S)) (f : P → ℝ) :
    price x (fun i j => |f i - f j|) ≤ price y (fun i j => |f i - f j|) := by
  cases isEmpty_or_nonempty P with
  | inl _ => simp [price]
  | inr hp =>
    suffices ∀ (s : Finset ℝ) (g : P → ℝ), (∀ i, g i ∈ s) →
        price x (fun i j => |g i - g j|) ≤ price y (fun i j => |g i - g j|) from
      this (Finset.univ.image f) f (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i))
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro g hg
      obtain ⟨i₀⟩ := hp
      have hs : s.Nonempty := ⟨g i₀,hg i₀⟩
      let M := s.max' hs
      have hM : M ∈ s := s.max'_mem hs
      let t := s.erase M
      have mem (i : P) (hi : g i ≠ M) : g i ∈ t := Finset.mem_erase.mpr ⟨hi,hg i⟩
      by_cases ht : t.Nonempty
      · let m := t.max' ht
        have hm : m ∈ t := t.max'_mem ht
        have le : m ≤ M := s.le_max' _ (Finset.mem_of_mem_erase hm)
        have other (i) (hi : g i ≠ M) : g i ≤ m := t.le_max' _ (mem i hi)
        have reduced (i : P) : min (g i) m ∈ t := by
          by_cases hi : g i = M
          · rwa [hi,min_eq_right le]
          · rw [min_eq_left (other i hi)]
            exact mem i hi
        rw [split_price x g m M le other, split_price y g m M le other]
        exact add_le_add (ih t (Finset.erase_ssubset hM) (fun i => min (g i) m) reduced)
          (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr le))
      · have same (i : P) : g i = M := by
          by_contra hi
          exact ht ⟨_,mem i hi⟩
        simp [price,same]

end
end Eto.Wires
