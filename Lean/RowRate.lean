import RowRadix

/-! Apply the Fourier estimate with an explicit number of bits. The size estimates follow the earlier short_points proof. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J Z : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]

def precision (t : Entry I → ℤ) (u : Entry J → ℤ) (L : ℕ) :=
  1 + Fintype.card (Entry I) + rate t + rate u + L

/-- The precision is fixed before the length is chosen. -/
theorem tight_order (h : ShortMasks t u) :
    ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J n),
        (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
        (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
        ∀ R : ℕ, 0 < R → R ≤ 2^(L*n) →
          Tight (fun i => contract u (M i)) (tpow t n) (precision t u L*n) R := by
  intro L ε he
  let d := Fintype.card (Entry I)
  let C := 1 + d + rate t + rate u + L
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [h (13*C) (min ε (Real.log 2)) (lt_min he hp),eventually_gt_atTop 0]
      with n hn hn0
  obtain ⟨W,fW,M,cnt,bit,test⟩ := hn
  have le (r : ℝ) (hr : min ε (Real.log 2) ≤ r) :
      (Fintype.card W : ℝ) ≤ Real.exp (r*n) :=
    cnt.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (by positivity)))
  refine ⟨W,fW,M,le _ (min_le_left _ _), bit,?_⟩
  have cm : 1 ≤ C*n := Nat.mul_pos (by unfold C; omega) hn0
  have card : Fintype.card (Words I n) ≤ 2^(C*n) := by
    change Fintype.card (Fin n → Entry I) ≤ 2^(C*n)
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left ((show d ≤ C by unfold C; omega).trans Nat.lt_two_pow_self.le) _
  have count : Fintype.card W ≤ 2^(C*n) := by
    have two := le _ (min_le_right _ _)
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)] at two
    exact (show Fintype.card W ≤ 2^n by exact_mod_cast two).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left n (by unfold C; omega)))
  apply tight_of_short cm (Nat.mul_le_mul_right n (by unfold C; omega)) card count
  · intro i j
    rw [pow_mul]
    exact (ShortMasks.contract_bound u (M i) (bit i) j).trans (pow_le_pow_left₀
      (by positivity) ((mass_rate u).trans (pow_le_pow_right₀ (by norm_num)
        (by unfold C; omega))) _)
  · intro j
    have big : |tpow t n j| ≤ (2:ℤ)^(rate t*n) := by
      change |∏ k, t (j k)| ≤ _
      rw [abs_prod,pow_mul]
      have h1 (k : Fin n) : |t (j k)| ≤ (2:ℤ)^(rate t) :=
        (single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _)
          (mem_univ (j k))).trans (mass_rate t)
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ => abs_nonneg (t (j k)))
        (fun k _ => h1 k)
    have plus : |tpow t n j| + 1 ≤ (2:ℤ)^(rate t*n+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (n := rate t*n) (by norm_num : (1:ℤ) ≤ 2)]
    apply (mul_le_mul_of_nonneg_right plus (by positivity : 0 ≤ (2:ℤ)^(L*n))).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold C
    simp only [add_mul,one_mul]
    omega
  · intro e he'
    exact test e (fun j => by rw [mul_assoc]; exact he' j)


omit [∀ p,Fintype (I p)] in
theorem grouped_rows [Fintype C] (M : C → SiteMatrices I J q) {R n : ℕ}
    (pos : 0 < R) (h : Grouped (fun i => contract u (M i)) (tpow t q) k n R)
    (p : P) (v : out I p q) (cnt : n+2 ≤ 2^a) :
    Recover (supply u M p) (demand t q p v) k a R := by
  obtain ⟨V,z,cap,ok,eq⟩ := h
  refine ⟨Option (Option (Fin n)),inferInstance,fun j => V j ∘ replaceAt p v,
    ?_,fun j x => cap j _,fun j => slice_mod M p v (ok j),scaled z R pos eq p v⟩
  simpa only [Fintype.card_option,Fintype.card_fin] using cnt

end
end Eto.Rows
