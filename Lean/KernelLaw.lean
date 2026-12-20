import Mixture
import EntropyTransfer

/-!
# A single kernel for all output laws

The selected word is chosen before there is any output probability law.
Rows with zero output amplitude can have zero mass. All true rows are
probability vectors supported on the given expansion of the supply.
-/

namespace Eto.Joint
noncomputable section
open scoped Classical
open Filter Eto.Gibbs Eto.Support

variable {X U : Type} [Fintype X] [Fintype U]

def Law (h : X → ℝ) (s : X → Prop) : Prop :=
  (∀ x, 0 ≤ h x) ∧ ∑ x, h x = 1 ∧ ∀ x, h x ≠ 0 → s x

def push (K : X → U → ℝ) (h : X → ℝ) (a : U) : ℝ := ∑ x, h x * K x a

structure Channel (s : X → Prop) (v : U → Prop) (K : X → U → ℝ) : Prop where
  pos : ∀ x a, 0 ≤ K x a
  valid : ∀ x, s x → Law (K x) v

theorem Channel.law {s : X → Prop} {v : U → Prop} {K : X → U → ℝ} (hk : Channel s v K)
    {h : X → ℝ} (hh : Law h s) : Law (push K h) v := by
  refine ⟨fun a => Finset.sum_nonneg fun x _ => mul_nonneg (hh.1 x) (hk.pos x a),?_,?_⟩
  · unfold push
    rw [Finset.sum_comm,← hh.2.1]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : h x = 0
    · simp [hx]
    rw [← Finset.mul_sum,(hk.valid x (hh.2.2 x hx)).2.1,mul_one]
  · intro a ha
    by_contra hv
    apply ha
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : h x = 0
    · rw [hx,zero_mul]
    exact mul_eq_zero_of_right _ (by
      by_contra he
      exact hv ((hk.valid x (hh.2.2 x hx)).2.2 a he))

variable {D A : Type} [Fintype D] [Fintype A]

def H (h : X → ℝ) (f : X → D) := entropy (marg h f)

set_option maxHeartbeats 600000 in
theorem Channel.control {s : X → Prop} {v : U → Prop} {K : X → U → ℝ}
    (hk : Channel s v K) (f : X → D) (g : U → A)
    (q : D → ℝ) (hq : ∀ d, 0 ≤ q d) (sq : ∑ d, q d ≤ 1)
    {n : ℕ} {E : ℝ}
    (pt : ∀ x, s x → 0 < q (f x) ∧ -Real.log (q (f x)) ≤ n * H (K x) g + E)
    {h : X → ℝ} (hh : Law h s) :
    H h f ≤ n * H (push K h) g + E := by
  have conc : ∑ x, h x * H (K x) g ≤ H (push K h) g := by
    unfold H
    have he : marg (push K h) g = fun d => ∑ x, h x * marg (K x) g d := marg_mix h K g
    rw [he]
    exact entropy_mix h (fun x => marg (K x) g) hh.1 hh.2.1 (fun x a =>
      Finset.sum_nonneg fun u _ => hk.pos x u)
  apply (marginal q f h hq sq hh.1 hh.2.1 (fun x hx => (pt x (hh.2.2 x hx)).1)).trans
  calc
    _ ≤ ∑ x, h x * (n * H (K x) g + E) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : h x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (pt x (hh.2.2 x hx)).2 (hh.1 x)
    _ = n * (∑ x, h x * H (K x) g) + E := by
      simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (h _) (n:ℝ),
        ← Finset.mul_sum,← Finset.sum_mul,hh.2.1,one_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left conc (Nat.cast_nonneg n)) E

variable {P : Type}
variable {I J B : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p, Fintype (B p)]
variable {n : ℕ}

/-- A code and one joint probability law per live output label. Unlike a
scalar entropy bound, the same kernel and codes work at every weight. -/
def Witness (s : X → Prop) (v : U → Prop) (f : ∀ p, X → I p) (g : ∀ p, U → B p)
    (K : X → U → ℝ) (n : ℕ) (E : P → ℝ) : Prop :=
  Channel s v K ∧ ∀ p, ∃ q : I p → ℝ, (∀ d, 0 ≤ q d) ∧ (∑ d, q d ≤ 1) ∧
    ∀ x, s x → 0 < q (f p x) ∧ -Real.log (q (f p x)) ≤ n * H (K x) (g p) + E p

theorem Witness.bound {s : X → Prop} {v : U → Prop}
    {f : ∀ p, X → I p} {g : ∀ p, U → B p} {K : X → U → ℝ} {E : P → ℝ}
    (hw : Witness s v f g K n E) {h : X → ℝ} (hh : Law h s) (p : P) :
    H h (f p) ≤ n * H (push K h) (g p) + E p := by
  obtain ⟨q,hq,sq,hpt⟩ := hw.2 p
  exact hw.1.control _ _ q hq sq hpt hh

end
end Eto.Joint
