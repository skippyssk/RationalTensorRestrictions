import FlatRank
import ExactOne

/-! # A rooted tree with one physical tensor site at every vertex

The edge entering a non-root vertex p has alphabet K p.
The port for K root will be a singleton in the comparison theorem.
-/
namespace Eto.WireTree
open Eto.Incidence
open scoped Classical
noncomputable section

structure Scheme (P : Type) [Fintype P] where
  root : P
  below : P → Finset P
  kids : P → Finset P
  top : below root = Finset.univ
  self : ∀ p, p ∈ below p
  sub : ∀ p q, q ∈ kids p → below q ⊆ below p
  avoid : ∀ p q, q ∈ kids p → p ∉ below q
  cover : ∀ p i, i ∈ below p → i ≠ p → ∃ q ∈ kids p, i ∈ below q
  apart : ∀ p q r, q ∈ kids p → r ∈ kids p → q ≠ r → Disjoint (below q) (below r)
  incoming : ∀ p i j, j ∈ kids i → i ∉ below p → j ∈ below p → j = p
  parent : ∀ p q r, r ∈ kids p → r ∈ kids q → p = q

variable {P : Type} [Fintype P] {K : P → Type}

abbrev Port (R : Scheme P) (K : P → Type) (p : P) := K p × Label K (R.kids p)

def plug (R : Scheme P) (z : ∀ p,K p) (p : P) : Port R K p := (z p,fun i => z i.val)

def net (R : Scheme P) (K : P → Type) (b : ∀ p,Port R K p) : ℚ :=
  if ∀ p, ∀ j : ↥(R.kids p), (b p).2 j = (b j.val).1 then 1 else 0

end
end Eto.WireTree
