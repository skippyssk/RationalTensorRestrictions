import FibreLimit

/-! Sum the logarithmic contribution of independent prime fields at their own block lengths. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def ManyPrimes (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s L : ℕ, 0 < s → ∃ (H : Type) (_ : Fintype H) (p a q : H → ℕ),
    Function.Injective p ∧
    (∀ i, Nat.Prime (p i) ∧ s*(a i+1) ≤ q i ∧ Over t u (q i) (2^(a i)) (ZMod (p i))) ∧
    (L:ℝ)*Real.log 2 ≤ ∑ i, Real.log (p i) / (q i:ℝ)

theorem mass [Fintype H] {Q L : ℕ} (p q f : H → ℕ)
    (pos : ∀ i, 0 < p i) (length : ∀ i, 0 < q i)
    (multiple : ∀ i, f i*q i = Q)
    (le : (L:ℝ)*Real.log 2 ≤ ∑ i, Real.log (p i) / (q i:ℝ)) :
    (2:ℤ)^(L*Q) ≤ ∏ i, (p i:ℤ)^(f i) := by
  have goal : (2:ℝ)^(L*Q) ≤ ∏ i, (p i:ℝ)^(f i) := by
    have pp (i) : 0 < (p i:ℝ) := by exact_mod_cast pos i
    apply (Real.log_le_log_iff (by positivity) (prod_pos (fun i _ => pow_pos (pp i) _))).mp
    rw [Real.log_prod (fun i _ => (pow_pos (pp i) _).ne'),Real.log_pow,Nat.cast_mul]
    calc
      _ = Q*((L:ℝ)*Real.log 2) := by ring
      _ ≤ Q*(∑ i, Real.log (p i) / (q i:ℝ)) := by gcongr
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Real.log_pow,← multiple i,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ?_]
        exact_mod_cast (length i).ne'
  exact_mod_cast goal

theorem accumulating_of_primes (h : ManyPrimes t u) : Accumulating t u := by
  intro s L hs
  obtain ⟨H,fH,p,a,q,inj,each,le⟩ := h s L hs
  let Q := ∏ i, q i
  have pos (i) : 0 < q i := lt_of_lt_of_le (by positivity) (each i).2.1
  have dvd (i) : q i ∣ Q := dvd_prod_of_mem q (mem_univ i)
  choose f hf using dvd
  have mul (i) : f i*q i = Q := (mul_comm _ _).trans (hf i).symm
  refine ⟨Q,prod_pos (fun i _ => pos i),H,fH,fun i => p i,a,q,f,?_,
    mass p q f (fun i => (each i).1.pos) pos mul le,?_⟩
  · intro i j ne
    exact ((Nat.coprime_primes (each i).1 (each j).1).mpr (fun eq => ne (inj eq))).isCoprime
  · intro i
    obtain ⟨pr,bd,eq⟩ := each i
    exact ⟨by change 1 ≤ (p i:ℤ); exact_mod_cast pr.one_le,mul i,bd,direct_of_residue eq⟩

variable [∀ p,Fintype (I p)] [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem dyadic_of_prime_sum (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : ManyPrimes t u) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) :=
  dyadic_of_accumulating ht hu (accumulating_of_primes h)

theorem primes_separate (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : ManyPrimes t u) (bad : ¬ Recurs t u) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ∧
      ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) :=
  separating_of_failure ht hu (accumulating_of_primes h) bad

end
end Eto.Fibres
