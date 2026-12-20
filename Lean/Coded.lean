import SupportPower
import Gibbs
import Rounding

/-!
# Entropy of the output support

An upper bound on a support means a bound for *every* distribution on it.
Entropy is measured in nats. The same signed basis works for all output
distributions. It may depend on the weights and on the input expansion.
-/

namespace Eto.Support
noncomputable section
open scoped Classical
open Filter Eto.Gibbs
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}


def Upper {D : P → Type} [∀ p, Fintype (D p)] (θ : P → ℝ)
    (live : (∀ p, D p) → Prop) (R : ℝ) : Prop :=
  ∀ h : (∀ p, D p) → ℝ, (∀ x, 0 ≤ h x) → (∑ x, h x = 1) →
    (∀ x, h x ≠ 0 → live x) →
    ∑ p, θ p * entropy (marg h (fun x => x p)) ≤ R

def SignedBound (t : (∀ p,I p) → ℤ) (θ : P → ℝ) (n : ℕ) (R : ℝ) : Prop :=
  ∃ b : ∀ p, (Fin n → I p) → (Fin n → I p) → ℤ,
    (∀ p i x, |b p i x| ≤ 1) ∧
    (∀ p, LinearIndependent ℚ (fun i x => (b p i x : ℚ))) ∧
    Upper (D := fun p => Fin n → I p) θ (fun e => tested t b e ≠ 0) R

omit [DecidableEq P] in
private theorem upper_cut (r : ∀ p, (Fin n → A p) → ℕ) :
    ∃ T, ∀ p i, r p i < T := by
  let f (s : Σ p, Fin n → A p) := r s.1 s.2
  exact ⟨Finset.univ.sup f + 1,fun p i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ ⟨p,i⟩))⟩

set_option maxHeartbeats 850000 in
theorem coded {t : (∀ p,I p) → ℤ} {Y : (∀ p,A p) → ℂ} {δ ε R : ℝ}
    (θ : P → ℝ) (hs : ∑ p, θ p = 1) (hθ : ∀ p, 0 ≤ θ p)
    (hδ : 0 ≤ δ) (r : ∀ p, (Fin n → A p) → ℕ)
    (tr : ∀ T, Transfer t Y δ ε n T r)
    (hr : ∀ w : Grid A n, amplitude Y w ≠ 0 → ∑ p, θ p * (δ * r p (w p)) ≤ R) :
    SignedBound t θ n (R + ε*n) := by
  obtain ⟨T,hT⟩ := upper_cut r
  obtain ⟨b,l,sg,li,wt,support⟩ := tr T
  let q := fun p i => (if l p i < T then Real.exp (-(δ * l p i)) else 0) / Real.exp (ε*n)
  refine ⟨b,sg,li,?_⟩
  intro h hh sh live
  have good (x) (hx : h x ≠ 0) (p) : l p (x p) < T := by
    obtain ⟨w,_,hw⟩ := support x (live x hx)
    exact (hw p).trans_lt (hT p _)
  refine weighted (X := Grid I n) (D := fun p => Fin n → I p) θ q (fun p x => x p) h hθ ?_ ?_ hh sh ?_ ?_
  · intro p d
    unfold q
    split <;> positivity
  · intro p
    unfold q
    rw [← Finset.sum_div,div_le_one (by positivity)]
    exact wt p
  · intro p x hx
    simp only [q,ite_eq_left (good x hx p)]
    positivity
  · intro x hx
    obtain ⟨w,hw,le⟩ := support x (live x hx)
    calc
      _ ≤ ∑ p, θ p * (δ * r p (w p) + ε*n) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hθ p)
        simp only [q,ite_eq_left (good x hx p),Real.log_div (Real.exp_pos _).ne'
          (Real.exp_pos _).ne',Real.log_exp,neg_sub,sub_neg_eq_add]
        rw [add_comm]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast le p) hδ) _
      _ ≤ R + ε*n := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]
        exact add_le_add_left (hr w hw) _

end
end Eto.Support
