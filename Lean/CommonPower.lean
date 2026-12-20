import IntegralPower

/-!
# A bounded numerator for the combined approximant

Clearing the local dyadic denominators uses one scalar for all the
summands. Before applying that scalar, every coordinate of the total
integer array still has linear bit size, uniformly in the power.
-/

open Filter
namespace Eto
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular

private theorem sum_bits {B : Type} [Fintype B] {b k : ℕ}
    {f : B → ℤ} (count : Fintype.card B ≤ 2^b)
    (bound : ∀ x, |f x| ≤ (2:ℤ)^k) :
    |∑ x, f x| ≤ (2:ℤ)^(b+k) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => bound x)).trans
  rw [Finset.card_univ,nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

private theorem product_bits {B : Type} [Fintype B] {k : ℕ}
    {f : B → ℤ} (bound : ∀ x, |f x| ≤ (2:ℤ)^k) :
    |∏ x, f x| ≤ (2:ℤ)^(k*Fintype.card B) := by
  rw [Finset.abs_prod,pow_mul,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun x _ => bound x)

variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J : P → Type} [∀ p, Fintype (J p)]

/-- The number of terms and the absolute value of the whole integral
numerator are controlled independently of the tested coordinate. -/
theorem common_power {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (c : ℕ) (hc : 0 < c) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop, ∃ (W : Type) (_ : Fintype W)
      (α : ℚ) (N : W → SiteMatrices I J n),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (∀ x : Words I n, |∑ j, ∑ y : Words J n, tpow u n y *
        ∏ p, N j p (fun i => x i p) (fun i => y i p)| ≤ (2:ℤ)^(H*n)) ∧
      ∀ x : Words I n, Error (c*n) (((tpow t n x : ℤ) : ℚ) -
        α * ((∑ j, ∑ y : Words J n, tpow u n y *
          ∏ p, N j p (fun i => x i p) (fun i => y i p) : ℤ) : ℚ)) := by
  obtain ⟨H,ev⟩ := integral_power_common h c hc ε he
  obtain ⟨k,hk⟩ := bound_exists (fun y => (u y : ℚ))
  have hu (y) : |u y| ≤ (2:ℤ)^k := by exact_mod_cast hk y
  let a := Fintype.card (∀ p,J p)
  refine ⟨1+(a+(k+H*Fintype.card P)),?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨W,fin,α,N,count,card,bound,err⟩ := hn
  refine ⟨W,fin,α,N,count,?_,?_⟩
  · intro x
    rw [add_mul,one_mul,add_mul,add_mul,mul_right_comm H (Fintype.card P)]
    refine sum_bits card fun j => sum_bits (card_words _ _) fun y => ?_
    rw [abs_mul,pow_add]
    have h₁ : |tpow u n y| ≤ (2:ℤ)^(k*n) := by
      simpa only [tpow_apply,Fintype.card_fin] using
        product_bits (f := fun i => u (y i)) (fun i => hu _)
    have h₂ := product_bits (f := fun p =>
      N j p (fun i => x i p) (fun i => y i p)) (fun p => bound j p _ _)
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  · intro x
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,Finset.mul_sum]
    simpa only [Finset.mul_sum] using err x

end Eto

#print axioms Eto.common_power
