import OAI.NumberTheory.EllipticRank.Star.Power.Punch
import Regroup

/-!
# Aligned blocked comparison over the integers

A stronger witness than the one in ADL §A2. All summands share one
partition, all full blocks have the same size q, and at most one block
is shorter or longer. Its size is bounded by b*q. Its order-zero version
is a scalar and represents the absence of a residual block.

The parameter R > 0 measures overhead by 2^(floor(n/R)).
A fixed finite palette of integral restrictions is chosen before n.
A kernel realizing each palette entry can be fixed at that stage.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter

namespace Eto
variable {S X Y : Type} {n N q r : ℕ}

structure Palette (L : Layout S X) (M : Layout S Y) (u : Y → ℤ) (k : ℕ) where
  I : Type
  [fin : Fintype I]
  z : I → (Fin k → X) → ℤ
  valid : ∀ i, (M.pow k).Res (tpow u k) (L.pow k) (z i)

attribute [instance] Palette.fin

abbrev Split (n N q r : ℕ) := Fin n ≃ ((Fin N × Fin q) ⊕ Fin r)

def front (e : Split n N q r) (x : Fin n → X) (j : Fin N) (k : Fin q) : X :=
  x (e.symm (.inl (j,k)))

def back (e : Split n N q r) (x : Fin n → X) (i : Fin r) : X :=
  x (e.symm (.inr i))

variable {L : Layout S X} {M : Layout S Y} {u : Y → ℤ}

def word (e : Split n N q r) (A : Palette L M u q) (T : Palette L M u r)
    (i : Fin N → A.I) (j : T.I) (x : Fin n → X) : ℤ :=
  (∏ a, A.z (i a) (front e x a)) * T.z j (back e x)

/-- Every partition is encoded by a label per position. Nonempty fibres
are seeds. Equal labels must always end up in the same block. -/
def Blocked (L : Layout S X) (t : X → ℤ) (M : Layout S Y) (u : Y → ℤ) : Prop :=
  ∀ c R b : ℕ, 0 < c → 0 < R → 0 < b →
  ∃ q H : ℕ, 0 < q ∧
  ∃ (A : Palette L M u q) (T : ∀ r, Palette L M u r),
    (∀ i x, (T 0).z i x = 1) ∧
    ∀ᶠ n : ℕ in atTop, ∀ σ : Fin n → Fin n,
    (∀ i, (Finset.univ.filter fun j => σ j = i).card ≤ b) →
    ∃ (N r : ℕ) (e : Split n N q r),
      r ≤ b*q ∧ n = N*q+r ∧
      (∀ i j, σ i = σ j → EtoB2.block (e i) = EtoB2.block (e j)) ∧
      ∃ (W : Type) (_ : Fintype W) (a : W → Fin N → A.I) (v : W → (T r).I)
        (d : ℕ) (k : W → ℤ),
        Fintype.card W ≤ 2^(n/R) ∧ d ≤ H*n ∧
        (∀ i, |k i| ≤ (2:ℤ)^(H*n)) ∧
        ∀ x, Error (c*n) (tpow (fun j => (t j : ℚ)) n x -
          ∑ i, ((k i : ℚ) / 2^d) * word e A (T r) (a i) (v i) x)

theorem split_power {K : Type} [CommMonoid K] (f : X → K)
    (e : Split n N q r) (x : Fin n → X) :
    tpow f n x = tpow (tpow f q) N (front e x) * tpow f r (back e x) := by
  rw [tpow_apply, ← Equiv.prod_comp e.symm (fun i => f (x i)), Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  rfl

end Eto
