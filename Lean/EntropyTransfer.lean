import Coded
import MethodTypes

/-!
# Transfer of upper support bounds

This theorem quantifies over all distributions on both supports. The
supply expansion can use complex vectors. The demand basis on each
power is induced by linearly independent rational sign rows.
-/

namespace Eto.Support
noncomputable section
open scoped Classical
open Filter Eto.Gibbs
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}


private theorem empirical_upper (Y : (∀ p,A p) → ℂ) {θ : P → ℝ} {R : ℝ}
    (hu : Upper θ (fun a => Y a ≠ 0) R) (hn : 0 < n) (w : Grid A n)
    (hw : amplitude Y w ≠ 0) :
    ∑ p, θ p * entropy (freq (w p)) ≤ R := by
  let v : Fin n → ∀ p, A p := fun i p => w p i
  have live (x) (hx : freq v x ≠ 0) : Y x ≠ 0 := by
    obtain ⟨i,rfl⟩ := freq_ne v x hx
    exact fun eq => hw (Finset.prod_eq_zero (Finset.mem_univ i) eq)
  have h := hu (freq v) (freq_nonneg v) (sum_freq v hn) live
  simp only [marg_freq] at h
  exact h

/-- Every upper support bound on a complex expansion of the supply
holds up to an arbitrarily small rate on signed bases of all large demand
powers. This theorem does not assume equality with exact restriction. -/
theorem entropy_transfer {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    {R : ℝ} (hR : Upper θ (fun a => Y a ≠ 0) R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, SignedBound t θ n (n*(R+ε)) := by
  have half := half_pos he
  have laws := Filter.eventually_all.mpr fun p => type_codes (A p) half
  filter_upwards [transfer h Y V hu 1 zero_le_one half, laws,
    eventually_gt_atTop 0] with n tr law hn
  choose r hr hc using law
  have ok (T) := tr T r (fun p => by simpa using hr p)
  have price (w : Grid A n) (hw : amplitude Y w ≠ 0) :
      ∑ p, θ p * ((1:ℝ) * r p (w p)) ≤ n*R + ε/2*n := by
    calc
      _ ≤ ∑ p, θ p * (n * entropy (freq (w p)) + ε/2*n) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hθ p)
        rw [one_mul]
        exact hc p _
      _ = n * (∑ p, θ p * entropy (freq (w p))) + ε/2*n := by
        simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (θ _) (n:ℝ),
          ← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := by
        gcongr
        exact empirical_upper Y hR hn w hw
  rw [show (n:ℝ)*(R+ε) = n*R + ε/2*n + ε/2*n by ring]
  exact coded θ hs hθ zero_le_one r ok price

/-- The same conclusion from a one-copy Kraft code, without passing
through empirical types. -/
theorem length_transfer {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    (L : ∀ p,A p → ℝ) (hL : ∀ p a, 0 ≤ L p a)
    (hk : ∀ p, (∑ a, Real.exp (-L p a)) ≤ 1)
    {R : ℝ} (hR : ∀ a, Y a ≠ 0 → ∑ p, θ p * L p (a p) ≤ R) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, SignedBound t θ n (n*(R+ε)) := by
  have half := half_pos he
  obtain ⟨r,hr,price⟩ := rounding θ hs hθ Y L hL hk hR half
  filter_upwards [transfer h Y V hu (ε/2) half.le half] with n tr
  rw [show (n:ℝ)*(R+ε) = n*(R+ε/2) + ε/2*n by ring]
  exact coded θ hs hθ half.le (fun p => cost (r p))
    (fun T => tr T _ (fun p => Kraft.words (r p) _ (hr p) n)) (price n)

end
end Eto.Support
