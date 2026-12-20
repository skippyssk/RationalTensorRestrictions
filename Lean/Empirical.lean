import Gibbs

/-! # Empirical distributions of finite words -/

namespace Eto.Gibbs

open scoped Classical
noncomputable section
variable {X Y : Type} {n : ℕ}

def freq (w : Fin n → X) (x : X) : ℝ :=
  ((Finset.univ.filter fun i => w i = x).card : ℝ) / (n : ℝ)

theorem freq_nonneg (w : Fin n → X) (x : X) : 0 ≤ freq w x := by
  unfold freq
  positivity

theorem freq_ne (w : Fin n → X) (x : X) (h : freq w x ≠ 0) : ∃ i, w i = x := by
  by_contra! hn
  exact h (by simp [freq,hn])

theorem freq_eq_marg (w : Fin n → X) :
    freq w = marg (fun _ => (n : ℝ)⁻¹) w := by
  ext x
  simp only [freq,marg,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem sum_freq [Fintype X] (w : Fin n → X) (hn : 0 < n) :
    ∑ x, freq w x = 1 := by
  rw [freq_eq_marg]
  simpa [hn.ne'] using marg_sum (fun _ => (n : ℝ)⁻¹) w (fun _ => 1)

theorem marg_freq [Fintype X] (w : Fin n → X) (f : X → Y) :
    marg (freq w) f = freq (fun i => f (w i)) := by
  rw [freq_eq_marg, freq_eq_marg]
  ext y
  have eq := marg_sum (fun _ => (n : ℝ)⁻¹) w (fun x => if f x = y then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,← Finset.sum_filter] using! eq

end
end Eto.Gibbs
