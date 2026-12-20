import SmallTests
import TraceRate
import Denominator

/-! # One common open-path lift for short test detection

Each approximating cycle image absorbs its rational coefficient at the
first vertex. Summing the resulting lifts gives one simultaneous rank
budget, and the precision is fixed before the copy rate is requested.
-/
namespace Eto.RingNet
open Filter Eto.Support Eto.Angle
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

def iwire (m : ℕ) (E : Type) [DecidableEq E] (x : Fin (m+1) → E × E) : ℤ :=
  if ∀ i, (x i).2 = (x (finRotate (m+1) i)).1 then 1 else 0

@[simp] theorem cast_iwire (m : ℕ) (E : Type) [DecidableEq E] (x : Fin (m+1) → E × E) :
    (iwire m E x : ℚ) = wire m E x := by
  simp [iwire,wire]

variable {m n : ℕ} {I : Fin (m+1) → Type} [∀ p,Fintype (I p)]
    {E : Type} [Fintype E] [DecidableEq E] [Inhabited E]

theorem slack_approximate {W : Type} [Fintype W] (α : W → ℚ)
    (N : W → SiteMatrices I (fun _ => E × E) n) :
    Slack (I := fun p => Fin n → I p) (Fin n → E) (max 1 (Fintype.card W))
      (approximate (iwire m E) α N) := by
  let X (j : W) (x : Grid I n) :=
    α j * ∑ y : Fin n → Fin (m+1) → E × E, ((tpow (iwire m E) n y : ℤ) : ℚ) *
      ∏ p, (N j p (x p) (fun i => y i p) : ℚ)
  refine slack_sum X fun j => (power_iff (I := I) (E := E) (X j)).mpr ?_
  let r (p : Fin (m+1)) := if p = 0 then α j else 1
  refine ⟨fun p a b => r p * (N j p a b : ℚ),fun x => ?_⟩
  have scale : ∏ p, r p = α j := by simp [r]
  unfold X image
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.prod_mul_distrib,scale,tpow_apply,Int.cast_prod,cast_iwire]
  rw [mul_assoc, mul_comm (∏ i, wire m E (y i))]

theorem near_trace {t : (∀ p,I p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (wire m E)) (L : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ (s : ℕ) (Z : Grid I n → ℚ), 1 ≤ s ∧ (s : ℝ) ≤ Real.exp (ε*n) ∧
        Slack (I := fun p => Fin n → I p) (Fin n → E) s Z ∧ Near t c H n Z ∧
        ∀ e : Grid I n → ℤ, (∀ a, |e a| ≤ (2:ℤ)^(L*n)) →
          (∑ a, (e a : ℚ) * Z a = 0) → ∑ a, e a * entry t a = 0 := by
  obtain ⟨c,hc,detect⟩ := short_precision t L
  refine ⟨c,hc,fun ε he => ?_⟩
  have h' : Dyadic (fun i => (t i : ℚ)) (fun j => (iwire m E j : ℚ)) := by
    simpa only [cast_iwire] using h
  obtain ⟨H,ev⟩ := near_images h' c hc ε he
  refine ⟨H,?_⟩
  filter_upwards [ev,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨W,inst,α,N,count,near⟩ := hn
  refine ⟨max 1 (Fintype.card W),_,le_max_left _ _,?_,
    slack_approximate (fun _ => α) N,near,detect n hn0 _ near.2⟩
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (Real.one_le_exp (by positivity)) count

end
end Eto.RingNet

#print axioms Eto.RingNet.slack_approximate
#print axioms Eto.RingNet.near_trace
