import Tree
import Hub

/-! # The tree with edge dimensions prescribed by a rational array

The target is arbitrary. Nothing is assumed about a tensor network
representation of that target. The computed capacities suffice.
-/
namespace Eto
open Eto.Incidence Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate

variable {P : Type} [Fintype P] [DecidableEq P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}

theorem ExactRestriction.dyadic [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]
    (h : ExactRestriction x y) : Dyadic x y :=
  dyadic_iff_comparison.mpr (compareQ_iff_comparison.mp
    ((rational_order _ _).mp (Tensor.Arrays.modular_of_ordinary h)))

theorem Hub.iff_exact [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]
    (c : P) (full : Hub.Full c y) : Dyadic x y ↔ ExactRestriction x y := by
  let : Nonempty P := ⟨c⟩
  exact ⟨Hub.exact_of_full c full,ExactRestriction.dyadic⟩

namespace WireTree
noncomputable section
variable (R : Scheme P) {K : P → Type} [∀ p,Fintype (K p)]

theorem iff_exact [∀ p,Nonempty (I p)] [∀ p,Nonempty (K p)]
    (hr : Fintype.card (K R.root) = 1) :
    Dyadic x (net R K) ↔ ExactRestriction x (net R K) := by
  let : Nonempty P := ⟨R.root⟩
  exact ⟨exact_of_tree R hr,ExactRestriction.dyadic⟩

def dim (y : (∀ p,J p) → ℚ) (p : P) : ℕ :=
  if p = R.root then 1 else (flatten (R.below p) y).rank

abbrev Edge (y : (∀ p,J p) → ℚ) (p : P) := Fin (dim R y p)

def envelope (y : (∀ p,J p) → ℚ) := net R (Edge R y)

/-- The product of incident wire dimensions fits in the actual single-site rank. -/
def Saturated (y : (∀ p,J p) → ℚ) :=
  ∀ p, Fintype.card (Port R (Edge R y) p) ≤ (flatten {p} y).rank

theorem dim_bound (y : (∀ p,J p) → ℚ) (p : P) :
    (flatten (R.below p) y).rank ≤ Fintype.card (Edge R y p) := by
  change (flatten (R.below p) y).rank ≤ Fintype.card (Fin (dim R y p))
  rw [Fintype.card_fin,dim]
  split
  · rename_i hp
    subst p
    have ss : Subsingleton (Label J (R.below R.root)ᶜ) := by
      constructor
      intro a b
      funext j
      have incl (q : P) : q ∈ R.below R.root := by rw [R.top]; exact Finset.mem_univ _
      exact ((Finset.mem_compl.mp j.property) (incl j.val)).elim
    exact (Matrix.rank_le_card_width _).trans (Fintype.card_le_one_iff_subsingleton.mpr ss)
  exact le_rfl

theorem root_dim (y : (∀ p,J p) → ℚ) : Fintype.card (Edge R y R.root) = 1 := by
  simp [Edge,dim]

theorem factor (y : (∀ p,J p) → ℚ) : OneStep y (envelope R y) :=
  build R (root_dim R y) (dim_bound R y)

theorem embed (h : ∀ p, (flatten (R.below p) x).rank ≤ (flatten (R.below p) y).rank) :
    OneStep x (envelope R y) :=
  build R (root_dim R y) (fun p => (h p).trans (dim_bound R y p))

theorem via_envelope (h : Dyadic x y) : OneStep x (envelope R y) :=
  embed R fun p => flatten_rank_le (R.below p) h

end
end WireTree
end Eto
