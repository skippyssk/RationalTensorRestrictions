import GroupProduct

/-! Splitting configurations into a grouped word and its complementary word. -/

namespace Eto.Incidence
noncomputable section
open Eto.Support

variable {P : Type} [Fintype P] [DecidableEq P] {I : P → Type} {n : ℕ}

def splitWord (I : P → Type) (n : ℕ) (S : Finset P) :
    ((Fin n → Label I S) × (Fin n → Label I Sᶜ)) ≃ Grid I n where
  toFun u p i := if h : p ∈ S then u.1 i ⟨p,h⟩ else u.2 i ⟨p,Finset.mem_compl.mpr h⟩
  invFun x := (restrictWord S x, restrictWord Sᶜ x)
  left_inv u := by
    apply Prod.ext
    · funext i p
      simp only [restrictWord, dite_eq_left p.property]
    · funext i p
      simp only [restrictWord, dite_eq_right (Finset.mem_compl.mp p.property)]
  right_inv x := by
    funext p i
    by_cases h : p ∈ S <;> simp [h, restrictWord]

@[simp] theorem split_left (S : Finset P) (d : Fin n → Label I S)
    (y : Fin n → Label I Sᶜ) :
    restrictWord S (splitWord I n S (d,y)) = d :=
  congrArg Prod.fst ((splitWord I n S).symm_apply_apply (d,y))

@[simp] theorem split_right (S : Finset P) (d : Fin n → Label I S)
    (y : Fin n → Label I Sᶜ) :
    restrictWord Sᶜ (splitWord I n S (d,y)) = y :=
  congrArg Prod.snd ((splitWord I n S).symm_apply_apply (d,y))

@[simp] theorem split_restrict (S : Finset P) (x : Grid I n) :
    splitWord I n S (restrictWord S x, restrictWord Sᶜ x) = x :=
  (splitWord I n S).apply_symm_apply x

end
end Eto.Incidence

#print axioms Eto.Incidence.splitWord
#print axioms Eto.Incidence.split_left
#print axioms Eto.Incidence.split_right
#print axioms Eto.Incidence.split_restrict
