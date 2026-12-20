import KernelLaw

/-! # Turning simultaneous word domination into a single conditional law -/

namespace Eto.Joint
noncomputable section
open scoped Classical
open Eto.Gibbs Eto.Support
variable {P X U : Type} [Fintype P] [Fintype X] [Fintype U]
variable {D B : P → Type} [∀ p, Fintype (D p)] [∀ p, Fintype (B p)] {n : ℕ}

theorem cutoff (r : ∀ p, (Fin n → B p) → ℕ) :
    ∃ T, ∀ p w, r p w < T := by
  let F (s : Σ p, Fin n → B p) := r s.1 s.2
  exact ⟨Finset.univ.sup F + 1,fun p w =>
    Nat.lt_succ_of_le (Finset.le_sup (f := F) (Finset.mem_univ ⟨p,w⟩))⟩

set_option maxHeartbeats 1000000 in
omit [Fintype P] [Fintype X] in
theorem channel_of_words (s : X → Prop) (v : U → Prop)
    (f : ∀ p, X → D p) (g : ∀ p, U → B p)
    (hn : 0 < n) (l : ∀ p, D p → ℕ) (r : ∀ p, (Fin n → B p) → ℕ)
    {T : ℕ} (cut : ∀ p w, r p w < T)
    (E : P → ℝ) (η : ℝ)
    (mass : ∀ p, (∑ i, if l p i < T then Real.exp (-(l p i : ℝ)) else 0) ≤ Real.exp (E p))
    (rate : ∀ p w, (r p w : ℝ) ≤ n * entropy (freq w) + η*n)
    (lift : ∀ x, s x → ∃ w : Fin n → U, (∀ i, v (w i)) ∧
      ∀ p, l p (f p x) ≤ r p (fun i => g p (w i))) :
    ∃ K, Witness s v f g K n (fun p => E p + η*n) := by
  choose w hv hw using lift
  let K (x : X) : U → ℝ := if hx : s x then freq (w x hx) else fun _ => 0
  refine ⟨K,⟨?_,?_⟩,?_⟩
  · intro x a
    by_cases hx : s x
    · simp only [K,dite_eq_left hx]
      exact freq_nonneg _ _
    simp [K,hx]
  · intro x hx
    simp only [K,dite_eq_left hx]
    refine ⟨freq_nonneg _,sum_freq _ hn,?_⟩
    intro a ha
    obtain ⟨i,rfl⟩ := freq_ne (w x hx) a ha
    exact hv x hx i
  · intro p
    let q (d : D p) :=
      (if l p d < T then Real.exp (-(l p d : ℝ)) else 0) / Real.exp (E p)
    refine ⟨q,?_,?_,?_⟩
    · intro i
      unfold q
      split <;> positivity
    · unfold q
      rw [← Finset.sum_div,div_le_one (Real.exp_pos _)]
      exact mass p
    · intro x hx
      have a := hw x hx p
      have lt := a.trans_lt (cut p _)
      simp only [q,ite_eq_left lt,Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp,H,K,dite_eq_left hx,marg_freq]
      refine ⟨by positivity,?_⟩
      have b : (l p (f p x) : ℝ) ≤ r p (fun i => g p (w x hx i)) := by exact_mod_cast a
      linarith only [b,rate p (fun i => g p (w x hx i))]

end
end Eto.Joint
