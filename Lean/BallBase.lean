import BandTheorem

/-! Multiplicity tests at a fixed padded tensor. The extra alphabet repeats
each original entry. This does not change the number of layers. -/
namespace Eto.PermTest
open Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {L : Type} {d q : ℕ}

abbrev Padded (J : P → Type) (L : Type) : P → Type := fun p => J p × L
abbrev Entry (J : P → Type) := ∀ p, J p

def repeatEntry (u : Entry J → ℤ) (x : Entry (Padded J L)) : ℤ :=
  u (fun p => (x p).1)

def perturbed (u : Entry J → ℤ) (S : Fin d → Finset (Fin q))
    (V : Fin d → Fin q → Entry (Padded J L) → ℤ)
    (i : Fin d) (a : Fin q) (x : Entry (Padded J L)) : ℤ :=
  if a ∈ S i then V i a x else repeatEntry u x

def profile (V : Fin d → Fin q → Entry J → ℤ) (x : Fin d → Words J q)
    (σ : GroupAt P d) : ℤ :=
  ∏ i, ∏ a, V i a (act σ x i a)

variable [Fintype P] [DecidableEq P]

def BallBlind (L : Type) (u : Entry J → ℤ) (q k : ℕ) (g : GroupAt P d → ℤ) : Prop :=
  ∀ S : Fin d → Finset (Fin q), (∑ i, (S i).card) ≤ k →
    ∀ (V : Fin d → Fin q → Entry (Padded J L) → ℤ)
      (x : Fin d → Words (Padded J L) q),
      (∑ σ, g σ * profile (perturbed u S V) x σ) = 0

abbrev Extra (n : ℕ) := Bool × Fin (2^(n+2))

variable [∀ p, Fintype (I p)]

def BallWitness (t : Entry I → ℤ) (u : Entry J → ℤ) (q k : ℕ)
    (g : GroupAt P d → ℤ) : Prop :=
  BallBlind (Extra (letters I)) u q k g ∧
    ∃ x : Fin d → Words I q, (∑ σ, g σ * row t x σ) ≠ 0

def BoundedBalls (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s a : ℕ, 0 < s → ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, Band I q d →
    ∀ g : GroupAt P d → ℤ, BallWitness t u q (q*d/s) g →
      ∃ σ, (2:ℤ)^(a*q*d) < |g σ|

def FullBalls (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, Band I q d →
    ¬ ∃ g : GroupAt P d → ℤ, BallWitness t u q (q*d/s) g

end
end Eto.PermTest
