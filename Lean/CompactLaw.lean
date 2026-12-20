import Gibbs
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# A single exact tag law

Extract one convergent subsequence before choosing a cut. Continuity at
the boundary of the simplex uses the continuous function -x log x.
-/

namespace Eto.Angle

open Filter Topology Eto.Gibbs
variable {I C : Type} [Fintype I]

theorem continuous_entropy : Continuous (entropy (D := I)) := by
  change Continuous (fun p : I → ℝ => ∑ i, Real.negMulLog (p i))
  exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)

/-- A uniform arbitrarily small additive loss can be removed even when the
index type C is infinite. The limiting mass function works for every c. -/
theorem close (B : C → I → ℝ) (R : C → ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ c, R c ≤ entropy p + (∑ i, p i * B c i) + ε) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ c, R c ≤ entropy p + (∑ i, p i * B c i) := by
  choose p hn hs h using fun n : ℕ => approx (1 / ((n : ℝ) + 1)) (by positivity)
  let simplex : Set (I → ℝ) := Set.Icc 0 1 ∩ {x | ∑ i, x i = 1}
  have compact : IsCompact simplex := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hp (n : ℕ) : p n ∈ simplex := by
    refine ⟨⟨hn n,fun i => ?_⟩,hs n⟩
    exact (Finset.single_le_sum (f := p n) (fun j _ => hn n j)
      (Finset.mem_univ i)).trans_eq (hs n)
  obtain ⟨q,hq,φ,hφ,hlim⟩ := compact.tendsto_subseq hp
  refine ⟨q,hq.1.1,hq.2,fun c => ?_⟩
  have cont : Continuous (fun x : I → ℝ => entropy x + ∑ i, x i * B c i) :=
    continuous_entropy.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  have eps := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have lim := ((cont.tendsto q).comp hlim).add eps
  rw [add_zero] at lim
  exact ge_of_tendsto' lim (fun n => h (φ n) c)

end Eto.Angle
