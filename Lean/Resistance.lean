import Hidden
import SharpHeight

/-! # This failure persists in the quantifier order of the short tests -/
namespace Eto.Hidden
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open Chain (Bits ones)

theorem resistant_families (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ Real.exp (ε*n) ∧
    ∃ M : Fin n → SiteMatrices Bits Source n,
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
      Pivot.Short (fun j => contract y (M j)) (tpow ones n) (L*n) ∧
      Resistant M (2^(n/2)) := by
  filter_upwards [Chain.near_quadratic ε he, eventually_ge_atTop 16,
    eventually_ge_atTop (L+4)] with n hn hn16 hnL
  obtain ⟨C,b,t,r⟩ := obstruction n hn16
  refine ⟨hn.1,masks C,b,?_,r⟩
  have ord := Nat.mul_le_mul_right n hnL
  rw [add_mul] at ord
  have le : L*n ≤ n*n-3*n-1 := by omega
  exact fun e h => t e (fun a => (h a).trans (pow_le_pow_right₀ (by norm_num) le))

theorem same_pair : ShortMasks ones y ∧ FullMasks ones y := by
  have h := one.exact_restriction
  exact ⟨shortMasks_of_dyadic h.dyadic, fullMasks_of_exact h⟩

end Eto.Hidden
