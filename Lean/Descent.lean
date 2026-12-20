import Adelic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Descent for the aligned witnesses with integral palettes. Both the
block terms and the high error are defined over the rationals, so one
complex embedding detects the required bound for the remaining term.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter

namespace Eto

private theorem bit_overhead {R : ℕ} (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, R ≤ n → Real.exp (ε*n) ≤ (2:ℝ)^(n/R) := by
  have logpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / (2*R), by positivity, ?_⟩
  intro n hn
  have one : 1 ≤ n/R := (Nat.le_div_iff_mul_le hR).mpr (by simpa)
  have h : n ≤ R * (2 * (n/R)) :=
    (Nat.lt_mul_div_succ n hR).le.trans (Nat.mul_le_mul_left _ (by omega))
  have h' : (n:ℝ) ≤ R * (2 * ((n/R : ℕ) : ℝ)) := by exact_mod_cast h
  calc
    Real.exp (Real.log 2 / (2*R) * n) ≤
        Real.exp (((n/R : ℕ) : ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h' logpos.le).trans_eq (by ring)
    _ = (2:ℝ)^(n/R) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem rat_low {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    {x : ℚ} {b : ℕ} {l : K} (e : (x:K) = l)
    (h : ‖σ l‖ ≤ ((2:ℝ)^b)⁻¹) : |x| ≤ ((2:ℚ)^b)⁻¹ := by
  rw [← e, map_ratCast, Complex.norm_ratCast, ← Rat.cast_abs] at h
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using h

variable {S X Y : Type} {L : Layout S X} {t : X → ℤ} {M : Layout S Y} {u : Y → ℤ}

/-- The same palettes, including their empty-tail normalization, work
over the rationals. A single complex embedding suffices. -/
theorem Adelic.blocked {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ)
    (h : Adelic K L t M u) : Blocked L t M u := by
  intro c R b hc hR hb
  obtain ⟨ε,hε,overhead⟩ := bit_overhead hR
  obtain ⟨q,H,hq,A,T,unit,hT⟩ := h c ε b hc hε hb
  refine ⟨q,H,hq,A,T,unit,?_⟩
  filter_upwards [hT, eventually_ge_atTop R] with n hn large s hs
  obtain ⟨N,r,e,hr,len,seed,W,fin,a,v,d,k,hw,hd,hk,_,err⟩ := hn s hs
  refine ⟨N,r,e,hr,len,seed,W,fin,a,v,d,k,?_,hd,hk,?_⟩
  · exact_mod_cast hw.trans (overhead n large)
  intro x
  obtain ⟨z,l,eq,bl⟩ := err x
  refine ⟨z,rat_low σ ?_ (bl σ)⟩
  rw [← cast_tpow]
  push_cast
  rw [eq]
  ring

theorem adelic_iff_blocked {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ) :
    Adelic K L t M u ↔ Blocked L t M u :=
  ⟨Adelic.blocked σ, Blocked.adelic K⟩

end Eto
