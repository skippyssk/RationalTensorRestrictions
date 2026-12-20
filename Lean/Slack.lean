import TreeSplitCost
import TraceIff
import LiftSum
import RingPower

/-! # Simultaneous rank slack on the open path

An overhead of t on each of the m internal edges can be expanded into
exactly t^m restrictions of the closed cycle. Conversely, the sum of
any family of restrictions has a single lift with slack bounded by the
number of terms, with slack one sufficient for the empty sum.
-/
namespace Eto.RingNet
open Eto.Incidence Eto.WireTree

variable {m : ℕ} {I : Fin (m+1) → Type} [∀ p,Fintype (I p)]

def Slack (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    (t : ℕ) (x : (∀ p,I p) → ℚ) : Prop :=
  ∃ F : (∀ p,Opened I E p) → ℚ, (∀ a, x a = close F a) ∧
    ∀ p, (flatten ((path m).below p) F).rank ≤ t * Fintype.card (Internal m E p)

variable {E : Type} [Fintype E] [DecidableEq E] [Inhabited E]
    {x : (∀ p,I p) → ℚ}

theorem slack_sum {W : Type} [Fintype W] (X : W → (∀ p,I p) → ℚ)
    (h : ∀ w, OneStep (J := fun _ => E × E) (X w) (wire m E)) :
    Slack E (max 1 (Fintype.card W)) (fun a => ∑ w, X w a) := by
  obtain ⟨F,eq,bound⟩ := merge X (fun w => open_wire (h w))
  exact ⟨F,eq,fun p => (bound p).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

theorem split_slack_exact {t : ℕ} (h : Slack E t x) :
    ∃ (W : Type) (_ : Fintype W) (X : W → (∀ p,I p) → ℚ),
      Fintype.card W = t^m ∧
      (∀ w, OneStep (J := fun _ => E × E) (X w) (wire m E)) ∧
      ∀ a, x a = ∑ w, X w a := by
  obtain ⟨F,eq,bound⟩ := h
  let L (p : Fin (m+1)) := Fin (if p = 0 then 1 else t)
  have size : Fintype.card (∀ p,L p) = t^m := by
    rw [Fintype.card_pi,Fin.prod_univ_succ]
    simp [L]
  have root : Fintype.card (Internal m E (path m).root × L (path m).root) = 1 := by
    rw [Fintype.card_prod,internal_root,one_mul]
    exact Fintype.card_fin 1
  have fit : Fits (path m) F (fun p => Internal m E p × L p) := by
    intro p
    rw [Fintype.card_prod]
    by_cases hp : p = 0
    · subst p
      have one : Fintype.card (Internal m E 0) = 1 := internal_root m E
      simpa [one,L] using root_rank F
    · simpa [L,hp,mul_comm] using bound p
  obtain ⟨G,terms,rep⟩ := split_cost (path m) (K := Internal m E) (L := L)
    (build (path m) root fit)
  refine ⟨∀ p,L p,inferInstance,fun w => close (G w),size,?_,?_⟩
  · intro w
    exact shut_wire ⟨G w,necessary (path m) (terms w).dyadic,fun _ => rfl⟩
  · intro a
    simp only [eq,close,rep]
    exact Finset.sum_comm

theorem split_slack {t : ℕ} (ht : 1 ≤ t) (h : Slack E t x) :
    ∃ (W : Type) (_ : Fintype W) (X : W → (∀ p,I p) → ℚ),
      Fintype.card W ≤ t^(m+1) ∧
      (∀ w, OneStep (J := fun _ => E × E) (X w) (wire m E)) ∧
      ∀ a, x a = ∑ w, X w a := by
  obtain ⟨W,inst,X,card,terms,rep⟩ := split_slack_exact h
  exact ⟨W,inst,X,card.le.trans (Nat.pow_le_pow_right ht (Nat.le_succ _)),terms,rep⟩

end Eto.RingNet
