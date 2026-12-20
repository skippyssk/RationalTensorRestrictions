import Subadd

/-!
# Finite conditional entropy

Conditional mass is zero on events of mass zero. These events contribute
zero to the chain rule, independently of their conditional entropy.
-/

namespace Eto.Gibbs
open scoped Classical
noncomputable section

variable {X C D : Type} [Fintype X]

/-- Conditional mass of x given that c takes value z. -/
def given (h : X → ℝ) (c : X → C) (z : C) (x : X) : ℝ :=
  if c x = z then h x / marg h c z else 0

theorem given_nonneg (h : X → ℝ) (c : X → C) (hh : ∀ x, 0 ≤ h x)
    (z : C) (x : X) : 0 ≤ given h c z x := by
  exact ite_nonneg (div_nonneg (hh x) (Finset.sum_nonneg fun y _ => hh y)) le_rfl

theorem given_sum (h : X → ℝ) (c : X → C) (z : C) (hz : marg h c z ≠ 0) :
    ∑ x, given h c z x = 1 := by
  simp only [given,← Finset.sum_filter,← Finset.sum_div]
  exact div_self hz

private theorem marg_if (h : X → ℝ) (f : X → D) (d : D) :
    marg h f d = ∑ x, if f x = d then h x else 0 := by
  rw [marg, Finset.sum_filter]

/-- The joint mass factors, even when the conditioning event has mass zero. -/
theorem joint_given (h : X → ℝ) (c : X → C) (f : X → D) (hh : ∀ x, 0 ≤ h x)
    (z : C) (d : D) :
    marg h (fun x => (c x,f x)) (z,d) = marg h c z * marg (given h c z) f d := by
  by_cases hz : marg h c z = 0
  · rw [hz,zero_mul]
    rw [marg_if]
    apply Finset.sum_eq_zero
    intro x _
    split
    · rename_i eq
      have hcx : c x = z := congrArg Prod.fst eq
      have le : h x ≤ marg h c z := Finset.single_le_sum (f := h)
        (fun y _ => hh y) (Finset.mem_filter.mpr ⟨Finset.mem_univ x,hcx⟩)
      exact le_antisymm (le.trans hz.le) (hh x)
    · rfl
  have eq : marg (given h c z) f d =
      marg h (fun x => (c x,f x)) (z,d) / marg h c z := by
    rw [marg_if, marg_if h (fun x => (c x,f x)), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hc : c x = z <;> by_cases hf : f x = d <;> simp [given,hc,hf]
  rw [eq,mul_div_cancel₀ _ hz]

private theorem log_split (p q : ℝ) :
    -(p*q) * Real.log (p*q) =
      (-p * Real.log p) * q + p * (-q * Real.log q) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [Real.log_mul hp hq]
  ring

variable [Fintype C] [Fintype D]

/-- Joint entropy is the entropy of the conditioning observation plus
the expected entropy of the conditional observation. The argument
also works for an unnormalized finite nonnegative mass function. -/
theorem chain_entropy (h : X → ℝ) (c : X → C) (f : X → D)
    (hh : ∀ x, 0 ≤ h x) (_sh : ∑ x, h x = 1) :
    entropy (marg h (fun x => (c x, f x))) =
      entropy (marg h c) + ∑ z, marg h c z * entropy (marg (given h c z) f) := by
  unfold entropy
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [joint_given h c f hh z, log_split]
  by_cases hz : marg h c z = 0
  · simp [hz]
  have normalized : ∑ d, marg (given h c z) f d = 1 := by
    simpa only [mul_one,given_sum h c z hz] using
      marg_sum (given h c z) f (fun _ => 1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, normalized, mul_one]

end
end Eto.Gibbs

#print axioms Eto.Gibbs.given_nonneg
#print axioms Eto.Gibbs.given_sum
#print axioms Eto.Gibbs.joint_given
#print axioms Eto.Gibbs.chain_entropy
