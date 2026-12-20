import Precision
import Expansion

/-!
# Size of the expansion
The basis labels cost a fixed factor in the number of summands.
Coordinates of integral entries stay integral and have linear bit bounds.
-/

open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.RankCircuits
open Filter
namespace Eto.Field
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {P ι : Type} [Fintype P] 
variable {I J : P → Type} {n : ℕ}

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

theorem room (G : Type) [Fintype G] {c : ℕ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W],
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) → Fintype.card (W × G) ≤ 2^(n/c) := by
  have hp : 0 < 2*c := by omega
  obtain ⟨ε,hε,h⟩ := bit_overhead hp
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (2*c), eventually_ge_atTop (Fintype.card G*(2*c))]
    with n hn ng W _ hw
  have h₁ : Fintype.card W ≤ 2^(n/(2*c)) := by exact_mod_cast hw.trans (h n hn)
  have h₂ : Fintype.card G ≤ 2^(n/(2*c)) :=
    (Nat.le_div_iff_mul_le hp |>.mpr ng).trans Nat.lt_two_pow_self.le
  have e : n/(2*c) + n/(2*c) ≤ n/c := by
    rw [Nat.le_div_iff_mul_le hc]
    convert Nat.div_mul_le_self n (2*c) using 1
    ring
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul h₁ h₂).trans ((pow_add _ _ _).symm.le.trans
    (Nat.pow_le_pow_right (by decide) e))

variable (B : Module.Basis ι ℚ K) (π : K →ₗ[ℚ] ℚ)

theorem fixed_size [Fintype ι] (hB : ∀ i, IsIntegral ℤ (B i))
    (hz : ∀ x : K, IsIntegral ℤ x → ∃ z : ℤ, π x = z) :
    ∃ b : ℕ, ∀ g : ι × (P → ι), Modular.Small b (structureEntry B π g) := by
  obtain ⟨b,hb⟩ := bound_exists (fun g : ι × (P → ι) => structureEntry B π g)
  exact ⟨b,fun g => Whole.small (hz _ ((hB _).mul
    (IsIntegral.prod _ (fun _ _ => hB _)))) (hb g)⟩

private theorem denom {d h : ℕ} (hd : d ≤ h) : Modular.Small h (((2:ℚ)^d)⁻¹) := by
  refine Small.mono (k := d) ?_ hd
  exact ⟨by rw [abs_of_pos (by positivity)]
            exact (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans (one_le_pow₀ one_le_two),
    1, by simp⟩

theorem term_pure [Nonempty P] {a b H : ℕ} (hn : 1 ≤ n) {k : K} {d : ℕ}
    {M : KMatrix K I J n} (g : ι × (P → ι))
    (hb : Modular.Small b (structureEntry B π g))
    (hd : d ≤ H*n) (hk : Modular.Small (a+H*n) (B.repr k g.1))
    (hm : ∀ p r s, Modular.Small (a+H*n) (B.repr (M p r s) (g.2 p))) :
    Modular.Pure ((2*a+b+3*H)*n) (((cart I).pow n).prod ((cart J).pow n))
      (fun w => coefficient B π k d g * kernel B M g.2 w) := by
  have hδ : Modular.Small (a+H*n+b+H*n) (coefficient B π k d g) := by
    rw [coefficient, div_eq_mul_inv]
    exact (hk.mul hb).mul (denom hd)
  have hF : Modular.Pure (a+H*n) (((cart I).pow n).prod ((cart J).pow n))
      (kernel B M g.2) := by
    refine Pure.iff.mpr ⟨fun p w =>
      B.repr (M p (fun i => w.1 i p) (fun i => w.2 i p)) (g.2 p),?_,
      fun p _ => hm p _ _,fun _ => rfl⟩
    intro p w u e
    exact congrArg (fun r => B.repr r (g.2 p))
      (congrArg₂ (M p) (funext fun i => e.1 i p rfl) (funext fun i => e.2 i p rfl))
  refine ((Pure.const _ hδ).mul hF).mono ?_
  rw [add_mul, mul_assoc]
  have h := Nat.le_mul_of_pos_right (2*a+b) hn
  omega

end
end Eto.Field
