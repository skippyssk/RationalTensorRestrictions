import SignedTransfer
import PowerBudget
import Kraft

/-!
# Signed output bases for all large powers

Lengths are nonnegative integral multiples of a common positive mesh.
The output has subexponential Kraft overhead at each site. Every supported
output label is dominated, simultaneously at all sites, by a supported
input word. No rank assumption or basis over the integers is imposed on
the input expansion.
-/

namespace Eto.Support
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}


def cost {U : Type} (r : U → ℕ) (w : Fin n → U) := ∑ i, r (w i)

private theorem site_large {D U S : Type} [Fintype D] [Fintype U] [Fintype S]
    (H : ℕ) (V : U → S → ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (W : Type) [Fintype W], (Fintype.card W : ℝ) ≤ Real.exp ((ε/2)*n) →
      ∀ (N : W → (Fin n → D) → (Fin n → S) → ℤ),
      (∀ j x s, |N j x s| ≤ (2:ℤ)^(H*n)) → ∀ (T : ℕ) (r : (Fin n → U) → ℕ),
      (∑ w, Real.exp (-(δ * r w))) ≤ 1 →
      ∃ (b : (Fin n → D) → (Fin n → D) → ℤ) (l : (Fin n → D) → ℕ),
        (∀ i x, |b i x| ≤ 1) ∧ LinearIndependent ℚ (fun i x => (b i x : ℚ)) ∧
        (∀ i j w, r w < l i → ∑ x, (b i x : ℂ) * imageWord (N j) V w x = 0) ∧
        (∑ i, if l i < T then Real.exp (-(δ * l i)) else 0) ≤ Real.exp (ε*n) := by
  filter_upwards [power_budget he (Fintype.card D) (Fintype.card S) H
    (Fintype.card U * Fintype.card S)] with n hb W _ hW N hN T r hr
  have bits := count_bits (Fintype.card S) (Fintype.card D) H n
  have hL : 2 * Fintype.card (Fin n → D) * (Fintype.card S^n * 2^(H*n)) + 1 ≤
      2^((Fintype.card D + Fintype.card S + H)*n+2) := by simpa using bits
  obtain ⟨b,l,sg,li,hz,hc⟩ := site_rows N (B := 2^(H*n))
    (fun j x s => by exact_mod_cast hN j x s) V r T hL
  refine ⟨b,l,sg,li,hz,?_⟩
  apply (Kraft.cumulative _ _ _ T hc δ hδ).trans
  exact (mul_le_of_le_one_right (by positivity) hr).trans (hb _ hW)

variable [∀ p, Fintype (I p)]

/-- The finite conditions obtained from a modular comparison. Every
nonzero output entry is at a label which is supported by the input
at least as high in every coordinate. -/
def Transfer (t : (∀ p,I p) → ℤ) (Y : (∀ p,A p) → ℂ)
    (δ ε : ℝ) (n T : ℕ) (r : ∀ p, (Fin n → A p) → ℕ) : Prop :=
  ∃ (b : ∀ p, (Fin n → I p) → (Fin n → I p) → ℤ)
    (l : ∀ p, (Fin n → I p) → ℕ),
    (∀ p i x, |b p i x| ≤ 1) ∧
    (∀ p, LinearIndependent ℚ (fun i x => (b p i x : ℚ))) ∧
    (∀ p, (∑ i, if l p i < T then Real.exp (-(δ * l p i)) else 0) ≤ Real.exp (ε*n)) ∧
    ∀ e, tested t b e ≠ 0 →
      ∃ w : Grid A n, amplitude Y w ≠ 0 ∧ ∀ p, l p (e p) ≤ r p (w p)

theorem transfer {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    (δ : ℝ) (hδ : 0 ≤ δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ) (r : ∀ p, (Fin n → A p) → ℕ),
      (∀ p, (∑ a, Real.exp (-(δ * r p a))) ≤ 1) → Transfer t Y δ ε n T r := by
  obtain ⟨c,hc,prec⟩ := power_precision t
  obtain ⟨H,ev⟩ := integral_power h c hc (ε/2) (by positivity)
  have site := (Filter.eventually_all.mpr fun p =>
    site_large (D := I p) H (V p) δ hδ he)
  filter_upwards [ev,site,eventually_gt_atTop 0] with n hn hsite hpos T r hr
  obtain ⟨a,k,sz,mag,bits⟩ := prec n hpos
  obtain ⟨W,inst,α,N,count,hN,err⟩ := hn
  choose b l sg li hz hc using fun p =>
    hsite p W count (fun j => N j p) (fun j => hN j p) T (r p) (hr p)
  refine ⟨b,l,sg,li,hc,?_⟩
  exact supported t u sz mag bits α N (fun x => err (transpose I n x)) Y V hu
    r b l sg hz

end
end Eto.Support
