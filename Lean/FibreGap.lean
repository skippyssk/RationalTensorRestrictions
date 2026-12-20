import FibreCriterion

/-! A separating pair is equivalent to finite success sets growing faster than any fixed exponential window. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p,Fintype (I p)] [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem separation_iff (hu : ∃ x, u x ≠ 0) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ∧
       ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    Windows t u ∧ ∃ r : ℕ, 0 < r ∧ ∀ᶠ q : ℕ in atTop,
      ∃ B : ℕ, ∀ p : ℕ, p.Prime → Reads t u q (2^(q/r)) p p → p < B := by
  constructor
  · rintro ⟨h,bad⟩
    obtain ⟨r,hr,step⟩ := finite_windows hu h bad
    exact ⟨(dyadic_iff_windows hu).mp h,r,hr,(step 0).mono fun _ a => a.2⟩
  rintro ⟨w,r,hr,fin⟩
  refine ⟨(dyadic_iff_windows hu).mpr w,?_⟩
  intro he
  obtain ⟨q,⟨B,cap⟩,all⟩ := (fin.and (unlimited_of_exact he r hr)).exists
  obtain ⟨p,prime,le,read⟩ := all B
  exact le.not_gt (cap p prime read)

theorem remove_multiplier (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Windows t u → ∀ s : ℕ, 0 < s → ∃ q a : ℕ, s*(a+1) ≤ q ∧
      ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ Reads t u q (2^a) p 1) := by
  rw [dyadic_iff_windows hu,exact_iff_recurs ht hu]
  simp only [Recurs,unscaled_iff]

end
end Eto.Fibres
