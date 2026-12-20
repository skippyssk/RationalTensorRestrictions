import Splice

/-! # Moving coefficients to simultaneous permutations on spare slots -/
namespace Eto.PermTest
open Trains Finset
open scoped Classical
noncomputable section

variable {P : Type} {I J : P → Type} {d q : ℕ}

/-- Agreement on every function of a sequence of labels. -/
def actsAs (U : Type) (w : Equiv.Perm (Fin d) → ℤ) (z : ℤ) : Prop :=
  ∀ (x : Fin d → U) (f : (Fin d → U) → ℤ),
    ∑ τ, w τ * f (x ∘ τ) = z * f x

theorem actsAs.map {U V : Type} {w : Equiv.Perm (Fin d) → ℤ} {z : ℤ}
    (a : actsAs U w z) (f : V → U) (g : U → V) (e : ∀ v, g (f v) = v) :
    actsAs V w z := by
  intro x F
  have h := a (f ∘ x) (fun y => F (fun i => g (y i)))
  simp only [Function.comp_apply,e] at h
  exact h

variable [Fintype P] [DecidableEq P] [Nonempty P]
    {w : GroupAt P d → Equiv.Perm (Fin d) → ℤ} {g : GroupAt P d → ℤ}

theorem apply_spares (v : Fin (d+d) → Fin q → Entry J → ℤ)
    (x : Fin (d+d) → Words J q)
    (h : ∀ σ, actsAs (Words J q) (w σ) (g σ)) :
    ∑ z, spliceSum w z * profile v x z =
      (∑ σ, g σ * profile (v ∘ firstSlot) (x ∘ firstSlot) σ) *
        ∏ i : Fin d, ∏ a, v (lastSlot i) a (x (lastSlot i) a) := by
  rw [spliceSum_apply,sum_mul]
  apply sum_congr rfl
  intro σ _
  simp only [splice_profile, mul_assoc]
  exact h σ (x ∘ lastSlot)
    (fun y => profile (v ∘ firstSlot) (x ∘ firstSlot) σ *
      ∏ i : Fin d, ∏ a, v (lastSlot i) a (y i a))

theorem blind_spares {L : Type} {u : Entry J → ℤ} {k : ℕ}
    (blind : BallBlind L u q k g)
    (h : ∀ σ, actsAs (Words (Padded J L) q) (w σ) (g σ)) :
    BallBlind L u q k (spliceSum w) := by
  intro S hS V x
  have he : (∑ i : Fin d, ((S ∘ firstSlot) i).card) ≤ k := by
    rw [← Equiv.sum_comp (finSumFinEquiv (m := d) (n := d)),Fintype.sum_sum_type] at hS
    exact (Nat.le_add_right _ _).trans hS
  rw [apply_spares _ _ h]
  exact mul_eq_zero_of_left (blind _ he (V ∘ firstSlot) (x ∘ firstSlot)) _

omit [Fintype P] [DecidableEq P] [Nonempty P] in
private theorem constant_profile (t : Entry I → ℤ)
    (x : Fin d → Words I q) (σ : GroupAt P d) :
    row t x σ = profile (fun _ _ => t) x σ := by
  unfold row base profile
  rw [prod_comm]
  rfl

theorem detect_spares {t : Entry I → ℤ}
    (h : ∀ σ, actsAs (Words I q) (w σ) (g σ))
    (hdet : ∃ x : Fin d → Words I q, (∑ σ, g σ * row t x σ) ≠ 0) :
    ∃ y : Fin (d+d) → Words I q, (∑ z, spliceSum w z * row t y z) ≠ 0 := by
  obtain ⟨x,hx⟩ := hdet
  simp only [constant_profile] at hx
  obtain ⟨σ, hσ⟩ : ∃ σ, profile (fun _ _ => t) x σ ≠ 0 := by
    by_contra! hn
    exact hx (sum_eq_zero fun z _ => by rw [hn z,mul_zero])
  let y : Fin (d+d) → Words I q := Sum.elim x (act σ x) ∘ finSumFinEquiv.symm
  have hy : y ∘ firstSlot = x := by funext i; simp [y,firstSlot]
  have hz (i : Fin d) : y (lastSlot i) = act σ x i := by
    unfold y lastSlot
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  refine ⟨y,?_⟩
  simp only [constant_profile]
  rw [apply_spares _ _ h,hy]
  simp only [hz]
  exact mul_ne_zero hx hσ

end
end Eto.PermTest
