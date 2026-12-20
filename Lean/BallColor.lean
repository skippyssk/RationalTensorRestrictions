import BallBase

/-! Encoding a transported-color constraint by changing only selected
one-copy factors on the fixed padded format. -/
namespace Eto.PermTest
open Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {J : P → Type}
  {L : Type} {d q k : ℕ}

theorem BallBlind.test {C : Type} [Fintype C] {g : GroupAt P d → ℤ} {u : Entry J → ℤ}
    (h : BallBlind L u q k g) (c : Fin d → C)
    (S : Fin d → Finset (Fin q)) (z : Fin d → Fin q → L)
    (cost : (∑ i, (S i).card) ≤ k)
    (matchCode : ∀ i j, c i = c j ↔ ∀ a ∈ S i, z i a = z j a)
    (b : P → Fin d → C) (y : Fin d → Words J q) :
    (∑ σ, if key c σ = b then g σ * row u y σ else 0) = 0 := by
  by_cases poss : ∃ τ : GroupAt P d, key c τ = b
  · obtain ⟨τ,rfl⟩ := poss
    let V (i : Fin d) (a : Fin q) (v : Entry (Padded J L)) :=
      if ∀ p, z i a = (v p).2 then repeatEntry u v else 0
    let x : Fin d → Words (Padded J L) q :=
      fun j a p => (y j a p, z ((τ p).symm j) a)
    apply Eq.trans _ (h S cost V x)
    apply sum_congr rfl
    intro σ _
    by_cases he : key c σ = key c τ
    · simp only [he,↓reduceIte]
      apply congrArg (g σ * ·)
      unfold row base profile
      rw [prod_comm (s := (univ : Finset (Fin q)))]
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro a _
      by_cases ha : a ∈ S i
      · have code (p : P) : z i a = (act σ x i a p).2 := by
          apply (matchCode i ((τ p).symm (σ p i))).mp _ a ha
          exact ((key_eq c σ (key c τ)).mp he p i).symm
        simp only [perturbed,V,ha,↓reduceIte]
        split
        · rfl
        · contradiction
      · simp only [perturbed,ha,↓reduceIte]
        rfl
    · simp only [he,↓reduceIte]
      rw [key_eq] at he
      push Not at he
      obtain ⟨p,i,hp⟩ := he
      have bad := mt (matchCode i ((τ p).symm (σ p i))).mpr (Ne.symm hp)
      push Not at bad
      obtain ⟨a,ha,hne⟩ := bad
      have fail : ¬∀ p, z i a = (act σ x i a p).2 := fun good => hne (good p)
      symm
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ a)
        (by simp only [perturbed,ha,V,fail,↓reduceIte]))
  · push Not at poss
    exact sum_eq_zero fun σ _ => by simp [poss σ]

end
end Eto.PermTest
