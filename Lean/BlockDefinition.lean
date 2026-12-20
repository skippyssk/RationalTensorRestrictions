import GlobalTest

/-!
# The blocked test with integral number-field matrices

One catalogue is selected before the tensor power and the seeds. Its entries
are tuples of matrices, one per site. Taking a finite tuple of choices
from finite lists also produces a finite catalogue. An unused catalogue
entry may have length zero. A block in a tiling always has positive length.

The block index type, the permutation of the positions into those blocks,
the choice of matrices, and the dyadic scalar are chosen separately by
each summand. There is no shared partition beyond the prescribed seeds.
-/

open Filter
namespace Eto

variable {P : Type} {I J : P → Type} {n : ℕ}

/-- A finite list of integral local maps of bounded arity. -/
structure Catalogue (K : Type) [Field K] (I J : P → Type) where
  E : Type
  [fin : Fintype E]
  bound : ℕ
  size : E → ℕ
  bounded : ∀ a, size a ≤ bound
  op : ∀ a, KMatrix K I J (size a)
  integral : ∀ a p x y, IsIntegral ℤ (op a p x y)

attribute [instance] Catalogue.fin

variable {K : Type} [Field K]

/-- An ordered enumeration of each block, covering each position exactly once. -/
structure Tiling (A : Catalogue K I J) (n : ℕ) where
  B : Type
  [fin : Fintype B]
  pick : B → A.E
  pos : ∀ j, 0 < A.size (pick j)
  split : Fin n ≃ Σ j, Fin (A.size (pick j))

attribute [instance] Tiling.fin

variable {A : Catalogue K I J}

/-- Positions in the same prescribed seed lie in the same block. -/
def Tiling.Respects (s : Tiling A n) (σ : Fin n → Fin n) : Prop :=
  ∀ i j, σ i = σ j → (s.split i).1 = (s.split j).1

/-- Read the output word on one block, in the chosen order. -/
def Tiling.read (s : Tiling A n) (x : Words I n) (j : s.B) : Words I (A.size (s.pick j)) :=
  fun a => x (s.split.symm ⟨j,a⟩)

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

/-- Product over the blocks of the tensor obtained by applying the
catalogued local maps to the corresponding power of the supply. -/
def Tiling.eval (s : Tiling A n) (u : (∀ p,J p) → ℤ) (x : Words I n) : K :=
  ∏ j, evalK u (A.op (s.pick j)) (s.read x j)

/-- ADL §A2 on fixed integer representatives, with number-field coefficients
in all block maps, scalar numerators and high-error multipliers. Only the
archimedean sizes of the actual scalars and the denominator exponents
are bounded here. -/
def ADL (K : Type) [Field K] [NumberField K]
    (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) : Prop :=
  ∀ (c : ℕ) (ε : ℝ) (b : ℕ), 0 < c → 0 < ε → 0 < b →
  ∃ (H : ℕ) (A : Catalogue K I J),
    ∀ᶠ n : ℕ in atTop, ∀ σ : Fin n → Fin n,
    (∀ i, (Finset.univ.filter fun j => σ j = i).card ≤ b) →
    ∃ (W : Type) (_ : Fintype W) (s : W → Tiling A n)
      (d : W → ℕ) (k : W → K),
      (Fintype.card W : ℝ) ≤ Real.exp (ε*n) ∧
      (∀ i, (s i).Respects σ) ∧
      (∀ i, d i ≤ H*n) ∧
      (∀ i, IsIntegral ℤ (k i)) ∧
      (∀ i (τ : K →+* ℂ), ‖τ (k i / 2^(d i))‖ ≤ (2:ℝ)^(H*n)) ∧
      ∀ x : Words I n, ∃ z l : K, IsIntegral ℤ z ∧
        ((∏ j, t (x j) : ℤ) : K) =
          (∑ i, (k i / 2^(d i)) * (s i).eval u x) + 2^(c*n)*z + l ∧
        ∀ τ : K →+* ℂ, ‖τ l‖ ≤ ((2:ℝ)^(c*n))⁻¹

end Eto
