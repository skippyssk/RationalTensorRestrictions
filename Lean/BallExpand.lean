import BallSpike
import BallCount

/-! Expand arbitrary changes into coordinate spikes and apply the counting bound. -/
namespace Eto.PermTest
open Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {J : P → Type} [∀ p,Fintype (J p)]
  {L : Type} [Fintype L] {d q k r : ℕ}

private def flagChanges (S : Fin d → Finset (Fin q))
    (z : Fin d → Words (Padded J L) q) : Edits J L d q :=
  fun i a => if a ∈ S i then some (z i a) else none

private def coeff (S : Fin d → Finset (Fin q)) (V : Fin d → Fin q → Entry (Padded J L) → ℤ)
    (x : Fin d → Words (Padded J L) q) (i : Fin d) (a : Fin q)
    (v : Entry (Padded J L)) : ℤ :=
  if a ∈ S i then V i a v else if x i a = v then 1 else 0

theorem Blind.expand_marked {g : GroupAt P d → ℤ} {u : Entry J → ℤ}
    (h : Blind u q r k g) (hu : u ≠ 0)
    (S : Fin d → Finset (Fin q))
    (V : Fin d → Fin q → Entry (Padded J L) → ℤ)
    (x : Fin d → Words (Padded J L) q)
    (hs : ∀ z : Fin d → Words (Padded J L) q, Sparse (flagChanges S z) r k) :
    ∑ σ, g σ * profile (perturbed u S V) x σ = 0 := by
  let B (i : Fin d) (a : Fin q) (σ : GroupAt P d) (v : Entry (Padded J L)) :=
    coeff S V x i a v * (if a ∈ S i then (if act σ x i a = v then (1:ℤ) else 0)
      else repeatEntry u (act σ x i a))
  have each (i : Fin d) (a : Fin q) (σ : GroupAt P d) :
      perturbed u S V i a (act σ x i a) = ∑ v, B i a σ v := by
    by_cases ha : a ∈ S i <;> simp [B,coeff,perturbed,ha,mul_ite,ite_mul]
  have expand (σ : GroupAt P d) :
      profile (perturbed u S V) x σ = ∑ z : Fin d → Words (Padded J L) q,
          (∏ i, ∏ a, coeff S V x i a (z i a)) * profile (marked u (flagChanges S z)) x σ := by
    unfold profile
    simp_rw [each]
    simp only [Fintype.prod_sum]
    apply sum_congr rfl
    intro z _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro a _
    by_cases ha : a ∈ S i <;> simp [B,marked,flagChanges,ha]
  simp only [expand,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro z _
  simp_rw [mul_left_comm (g _)]
  rw [← mul_sum,h.spikes hu _ (hs z) x,mul_zero]

omit [∀ p,Fintype (J p)] [Fintype L] in
theorem BallBlind.of_zero {g : GroupAt P d → ℤ} (hk : k < q*d) :
    BallBlind L (0 : Entry J → ℤ) q k g := by
  intro S hs V x
  have ex : ∃ i a, a ∉ S i := by
    by_contra! h
    have hall : ∀ i, S i = univ := fun i => eq_univ_iff_forall.mpr (h i)
    simp [hall,Nat.mul_comm d] at hs
    omega
  obtain ⟨i,a,ha⟩ := ex
  apply sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ a)
    (by simp [perturbed,ha,repeatEntry]))

theorem eventually_ballBlind (L : Type) [Fintype L] (J : P → Type) [∀ p,Fintype (J p)]
    {r : ℕ} (hr : 0 < r) :
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, 0 < d →
      ∀ (g : GroupAt P d → ℤ) (u : Entry J → ℤ),
        Blind u q (2^(q/r)) (d/r) g → BallBlind L u q (q*d/s) g := by
  obtain ⟨s,hs,he⟩ := sparse_edits (Entry (Padded J L)) r hr
  refine ⟨s+1,by omega,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with q hq hpos d hd g u h
  by_cases hu : u = 0
  · rw [hu]
    exact BallBlind.of_zero (Nat.div_lt_self (Nat.mul_pos hpos hd) (by omega))
  intro S hS V x
  apply h.expand_marked hu S V x
  intro z
  apply hq d (flagChanges S z)
  have eq (i : Fin d) : (univ.filter fun a => flagChanges S z i a ≠ none) = S i := by
    ext a
    simp [flagChanges]
  simp_rw [eq]
  exact hS.trans (Nat.div_le_div_left (by omega) hs)

end
end Eto.PermTest
