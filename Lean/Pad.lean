import MixedCover

/-! Padding a family of locally filtered masks to a prescribed size.
The extra slots use zero gates, so no assumption on unused masks is needed. -/

namespace Eto.Hidden
open Eto.MixedCover

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
  [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {n k r : ℕ} [Nonempty (Fin k)]

theorem pad {W : Type} [Fintype W] (u : (∀ p,J p) → ℤ) (v : Words I n → ℤ)
    (M : Fin k → SiteMatrices I J n) (cnt : Fintype.card W ≤ r)
    (j : W → Fin k) (g : W → Gate I n) (hg : ∀ w p x, g w p x = 0 ∨ g w p x = 1)
    (pass : Passes u (fun w => trim (g w) (M (j w))) v) :
    ∃ (i : Fin r → Fin k) (h : Fin r → Gate I n),
      (∀ w p x, h w p x = 0 ∨ h w p x = 1) ∧
      Passes u (fun w => trim (h w) (M (i w))) v := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin r) by simpa using cnt)
  let i := Function.extend e j (fun _ => Classical.arbitrary (Fin k))
  let h := Function.extend e g (fun _ _ _ => (0:ℤ))
  have hi (w) : i (e w) = j w := e.injective.extend_apply _ _ _
  have hh (w) : h (e w) = g w := e.injective.extend_apply _ _ _
  have zero (w : Fin r) (hw : ¬∃ a, e a = w) : h w = fun _ _ => 0 :=
    Function.extend_apply' _ _ _ hw
  refine ⟨i,h,?_,?_,?_⟩
  · intro w p x
    by_cases hw : ∃ a, e a = w
    · obtain ⟨a,rfl⟩ := hw
      rw [hh]
      exact hg a p x
    · exact .inl (by rw [zero w hw])
  · intro w p x y
    by_cases hw : ∃ a, e a = w
    · obtain ⟨a,rfl⟩ := hw
      simpa only [hh,hi] using pass.1 a p x y
    · exact .inl (by simp [trim, zero w hw])
  · intro a ha
    apply pass.2 a
    intro w
    simpa only [hh,hi] using ha (e w)

end Eto.Hidden

#print axioms Eto.Hidden.pad
