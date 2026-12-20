import OpenBase

/-! # A path tensor with two additional physical labels

The trace uses the same closing label at the first and last site.
At every intermediate vertex that coordinate is fixed, independently
of the closing label.
-/
namespace Eto.RingNet
open Eto.Incidence Eto.WireTree
noncomputable section
variable {m : ℕ} {E : Type} [Inhabited E]

def splitOff (m : ℕ) (E : Type) [Inhabited E] :
    (E × (∀ p, Internal m E p)) ≃ (Fin (m+1) → E) where
  toFun z := join z.1 z.2
  invFun z := (z 0, fun p => ⟨if p = 0 then default else z p,fun h => by simp [h]⟩)
  left_inv z := by
    refine Prod.ext (by simp [join]) ?_
    funext p
    apply Subtype.ext
    by_cases hp : p = 0
    · exact (ite_eq_left hp).trans ((z.2 p).property hp).symm
    simp [join,hp]
  right_inv z := by
    funext p
    by_cases hp : p = 0 <;> simp [join,hp]

variable [Fintype E] [DecidableEq E]

theorem internal_root (m : ℕ) (E : Type) [Inhabited E] [Fintype E] [DecidableEq E] :
    Fintype.card (Internal m E (path m).root) = 1 := by
  rw [path_root,Fintype.card_eq_one_iff]
  exact ⟨⟨default,fun _ => rfl⟩,fun a => Subtype.ext (a.property rfl)⟩

theorem internal_size (p : Fin (m+1)) (hp : p ≠ 0) :
    Fintype.card (Internal m E p) = Fintype.card E := by
  refine Fintype.card_congr ⟨Subtype.val,fun x => ⟨x,fun e => (hp e).elim⟩,?_,?_⟩
  · intro x; rfl
  intro x; rfl

theorem split_sum (g : (Fin (m+1) → E) → ℚ) :
    ∑ z, g z = ∑ e : E, ∑ z : ∀ p,Internal m E p, g (join e z) := by
  rw [← Equiv.sum_comp (splitOff m E),Fintype.sum_prod_type]
  rfl

variable {I : Fin (m+1) → Type}
abbrev Opened (I : Fin (m+1) → Type) (E : Type) (p : Fin (m+1)) := I p × E

def close (F : (∀ p,Opened I E p) → ℚ) (a : ∀ p,I p) : ℚ :=
  ∑ e : E, F (fun p => (a p,ends m e p))

def Liftable [∀ p,Fintype (I p)] (E : Type) [Inhabited E] [Fintype E] [DecidableEq E]
    (x : (∀ p,I p) → ℚ) : Prop :=
  ∃ F : (∀ p,Opened I E p) → ℚ, Fits (path m) F (Internal m E) ∧ ∀ a, x a = close F a

end
end Eto.RingNet
