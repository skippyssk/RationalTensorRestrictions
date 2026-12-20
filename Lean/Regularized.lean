import EntropyTransfer
import PowerStability
import Relabel
import SignedInverse

/-!
# Regularized complex upper support is monotone for modular comparison

We specify the closed upper cut of the rate and use actual complex
product bases. This form also handles the empty support. No external
multiplicativity theorem or conjecture about spectral points is needed.
-/
namespace Eto.Support
noncomputable section
open scoped Classical
open Filter Eto.Gibbs
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}

open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.RankCircuits.Modular

theorem Expansion.relabel {u : (∀ p,J p) → ℤ} {θ : P → ℝ} {R : ℝ}
    (h : Expansion u θ R) (e : ∀ p,I p ≃ J p) :
    Expansion (fun x => u (Equiv.piCongrRight e x)) θ R := by
  obtain ⟨Y,V,hi,rep,hu⟩ := h
  let E := Equiv.piCongrRight e
  refine ⟨fun a => Y (E a),fun p a x => V p (e p a) (e p x),
    fun p => basis_relabel _ (hi p),?_,hu.relabel e⟩
  intro x
  rw [rep]
  symm
  exact Fintype.sum_equiv E _ _ fun _ => rfl

/-- Closed upper cut of the infimum over positive powers of
the minimum weighted support entropy per copy, over complex bases. -/
def RateBound (t : (∀ p,I p) → ℤ) (θ : P → ℝ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 0 < q ∧
    Expansion (I := fun p => Fin q → I p) (entry t) θ (q*(R+ε))

private theorem flatten {t : (∀ p,I p) → ℤ} {m q : ℕ} {θ : P → ℝ} {R : ℝ}
    (h : SignedBound (I := fun p => Fin q → I p) (entry t) θ m R) :
    Expansion (I := fun p => Fin (m*q) → I p) (entry t) θ R := by
  have h' := h.expansion.relabel (I := fun p => Fin (m*q) → I p)
    (fun p => pack m q (I p))
  have eq : (fun x : Grid I (m*q) =>
      entry (I := fun p => Fin q → I p) (entry t)
        (Equiv.piCongrRight (fun p => pack m q (I p)) x)) =
      (entry t : Grid I (m*q) → ℤ) := funext (fun x => entry_pack (m:=m) (q:=q) t x)
  rw [eq] at h'
  exact h'

theorem rate_mono {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    {R : ℝ} (rate : RateBound u θ R) : RateBound t θ R := by
  intro ε he
  obtain ⟨q,hq,Y,V,_,rep,hu⟩ := rate (ε/2) (half_pos he)
  have h' := entropy_transfer (t := entry t) (u := entry u)
    (I := fun p => Fin q → I p) (J := fun p => Fin q → J p) (A := fun p => Fin q → J p)
    (dyadic_power h q hq) θ hs hθ Y V rep hu (q*(ε/2)) (by positivity)
  obtain ⟨m,hm,hpos⟩ := (h'.and (eventually_gt_atTop 0)).exists
  refine ⟨m*q,Nat.mul_pos hpos hq,?_⟩
  rw [Nat.cast_mul,show (m:ℝ)*q*(R+ε) = m*(q*(R+ε/2)+q*(ε/2)) by ring]
  exact flatten hm

/-- It suffices to find any nonzero independent clearing. -/
def RationalRate (x : (∀ p,I p) → ℚ) (θ : P → ℝ) (R : ℝ) : Prop :=
  ∃ (a : ℚ) (t : (∀ p,I p) → ℤ), a ≠ 0 ∧ (∀ i, x i * a = t i) ∧ RateBound t θ R

variable [Nonempty P]

theorem rational_rate_cleared (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    {R : ℝ} {x : (∀ p,I p) → ℚ} {a : ℚ} {t : (∀ p,I p) → ℤ}
    (ha : a ≠ 0) (hx : ∀ i, x i * a = t i) :
    RationalRate x θ R ↔ RateBound t θ R := by
  refine ⟨?_,fun h => ⟨a,t,ha,hx,h⟩⟩
  rintro ⟨b,u,hb,hy,k⟩
  have hw := (cleared_iff (L := cart I) (M := cart I) ha hb hx hy).mp
    (Comparison.refl (cart I) x)
  exact rate_mono (dyadic_iff_comparison.mpr hw.comparison) θ hs hθ k

theorem rational_rate_mono {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}
    (h : Dyadic x y) (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    {R : ℝ} (rate : RationalRate y θ R) : RationalRate x θ R := by
  obtain ⟨a,b,t,u,ha,hb,hx,hy,_⟩ := concrete_all_fields h
  have hw := (matrix_iff_cleared (by positivity) (by positivity) hx hy).mp h
  exact ⟨a,t,by positivity,hx,rate_mono (dyadic_iff_comparison.mpr hw.comparison)
    θ hs hθ ((rational_rate_cleared θ hs hθ (by positivity) hy).mp rate)⟩

end
end Eto.Support
