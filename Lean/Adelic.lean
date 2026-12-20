import EtoStatement
import Arch
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The aligned block witnesses give the archimedean estimates of ADL §A2.
The maps, scalar numerators and high-error multipliers still have integer
coefficients. The same low-error vector works at every complex embedding.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter

namespace Eto
variable {S X Y : Type}

/-- The stronger common-partition form of the blocked test after scalar
extension. The finite palettes are fixed before both the power and the
seed partition. Only the first b*q + 1 tail palettes can be used. -/
def Adelic (K : Type) [Field K] [CharZero K]
    (L : Layout S X) (t : X → ℤ) (M : Layout S Y) (u : Y → ℤ) : Prop :=
  ∀ (c : ℕ) (ε : ℝ) (b : ℕ), 0 < c → 0 < ε → 0 < b →
  ∃ q H : ℕ, 0 < q ∧
  ∃ (A : Palette L M u q) (T : ∀ r, Palette L M u r),
    (∀ i x, (T 0).z i x = 1) ∧
    ∀ᶠ n : ℕ in atTop, ∀ σ : Fin n → Fin n,
    (∀ i, (Finset.univ.filter fun j => σ j = i).card ≤ b) →
    ∃ (N r : ℕ) (e : Split n N q r),
      r ≤ b*q ∧ n = N*q+r ∧
      (∀ i j, σ i = σ j → EtoB2.block (e i) = EtoB2.block (e j)) ∧
      ∃ (W : Type) (_ : Fintype W) (a : W → Fin N → A.I) (v : W → (T r).I)
        (d : ℕ) (k : W → ℤ),
        (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧ d ≤ H*n ∧
        (∀ i, |k i| ≤ (2:ℤ)^(H*n)) ∧
        (∀ i (τ : K →+* ℂ), ‖τ ((k i : K) / 2^d)‖ ≤ (2:ℝ)^(H*n)) ∧
        ∀ x, ∃ (z : ℤ) (l : K),
          ((tpow t n x : ℤ) : K) =
            (∑ i, ((k i : K) / 2^d) * (word e A (T r) (a i) (v i) x : K)) +
              2^(c*n) * z + l ∧
          ∀ τ : K →+* ℂ, ‖τ l‖ ≤ ((2:ℝ)^(c*n))⁻¹

private theorem real_overhead {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 0 < R ∧ ∀ n : ℕ, (2:ℝ)^(n/R) ≤ Real.exp (ε*n) := by
  obtain ⟨R,hR⟩ := exists_nat_gt (1 / ε)
  have hr : 0 < (R:ℝ) := lt_trans (by positivity) hR
  have one : 1 ≤ (R:ℝ) * ε := ((div_lt_iff₀ hε).mp hR).le
  refine ⟨R,by exact_mod_cast hr,fun n => ?_⟩
  have two : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have h : ((n/R : ℕ) : ℝ) * R ≤ n := by exact_mod_cast Nat.div_mul_le_self n R
  calc
    (2:ℝ)^(n/R) ≤ Real.exp 1 ^ (n/R) := pow_le_pow_left₀ (by norm_num) two _
    _ = Real.exp ((n/R : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (ε*n) := by
      apply Real.exp_le_exp.mpr
      calc
        ((n/R : ℕ) : ℝ) ≤ ((n/R : ℕ) : ℝ) * ((R:ℝ)*ε) :=
          le_mul_of_one_le_right (by positivity) one
        _ ≤ ε*n := by
          rw [← mul_assoc, mul_comm ε]
          exact mul_le_mul_of_nonneg_right h hε.le

variable {L : Layout S X} {t : X → ℤ} {M : Layout S Y} {u : Y → ℤ}

/-- Extend scalars using one and the same integral construction. -/
theorem Blocked.adelic (K : Type) [Field K] [CharZero K]
    (h : Blocked L t M u) : Adelic K L t M u := by
  intro c ε b hc hε hb
  obtain ⟨R,hR,overhead⟩ := real_overhead hε
  obtain ⟨q,H,hq,A,T,hunit,hT⟩ := h c R b hc hR hb
  refine ⟨q,H,hq,A,T,hunit,?_⟩
  filter_upwards [hT] with n hn σ hσ
  obtain ⟨N,r,e,hr,len,seed,W,fin,a,v,d,k,hw,hd,hk,err⟩ := hn σ hσ
  refine ⟨N,r,e,hr,len,seed,W,fin,a,v,d,k,?_,hd,hk,fun i => arch_dyadic d (hk i),?_⟩
  · exact le_trans (by exact_mod_cast hw) (overhead n)
  intro x
  obtain ⟨z,l,eq,bl⟩ := arch_error (K := K) (err x)
  refine ⟨z,l,?_,bl⟩
  rw [← cast_tpow] at eq
  push_cast at eq
  rw [add_assoc]
  exact sub_eq_iff_eq_add'.mp eq

end Eto
