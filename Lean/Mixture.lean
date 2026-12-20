import Gibbs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Finite mixtures of mass functions

Averaging the joint masses gives a single law whose pushforwards are
the corresponding mixtures. Concavity bounds the entropy of each
pushforward from below by its average entropy.
-/

namespace Eto.Gibbs

/-- Jensen's inequality for entropy. The mixture weights sum to one.
Individual mass functions only need to be nonnegative. -/
theorem entropy_mix {X D : Type} [Fintype X] [Fintype D]
    (h : X → ℝ) (u : X → D → ℝ) (hh : ∀ x, 0 ≤ h x)
    (sh : ∑ x, h x = 1) (hu : ∀ x d, 0 ≤ u x d) :
    (∑ x, h x * entropy (u x)) ≤ entropy (fun d => ∑ x, h x * u x d) := by
  simp only [entropy, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun d _ =>
    Real.concaveOn_negMulLog.le_map_sum (p := fun x => u x d)
      (fun x _ => hh x) sh (fun x _ => hu x d)

/-- Taking a marginal commutes with finite linear combinations. -/
theorem marg_mix {X D U : Type} [Fintype X] [Fintype D] [Fintype U]
    (h : X → ℝ) (u : X → U → ℝ) (f : U → D) :
    marg (fun a => ∑ x, h x * u x a) f = fun d => ∑ x, h x * marg (u x) f d := by
  funext d
  simp only [marg, Finset.mul_sum]
  exact Finset.sum_comm

end Eto.Gibbs

#print axioms Eto.Gibbs.entropy_mix
#print axioms Eto.Gibbs.marg_mix
