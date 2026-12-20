import SharedWord
import EmpiricalChannel

/-! # A simultaneous theorem for arbitrary finite systems of overlapping groups -/
namespace Eto.Incidence
open scoped Classical
open Eto.Support Eto.Joint Eto.Gibbs Filter
noncomputable section
variable {P G : Type} [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p,Fintype (A p)]
variable {n : ℕ} (S : G → Finset P)

def penalty (I : P → Type) [∀ p,Fintype (I p)] (g : G) :=
  Real.log (Fintype.card (Label I (boundary S g)) : ℝ)

def RegionWitness (t : (∀ p,I p) → ℤ) (Y : (∀ p,A p) → ℂ)
    (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (b : RowList S I n) (K : (∀ g, GroupWord S I n g) → (∀ p,A p) → ℝ),
    (∀ g i d, |b g i d| ≤ 1) ∧
    (∀ g, LinearIndependent ℚ (fun i d => (b g i d : ℚ))) ∧
    Witness (fun e => score S t b e ≠ 0) (fun a => Y a ≠ 0)
      (fun g e => e g) (fun g a (p : ↥(S g)) => a p.val) K n
      (fun g => n * (penalty S I g + ε))

theorem boundary_mass (D : Type) [Fintype D] (n : ℕ) (η : ℝ) :
    (Fintype.card (Fin n → D) : ℝ) * Real.exp (η * n) ≤
      Real.exp (n * Real.log (Fintype.card D : ℝ) + η * n) := by
  rw [Real.exp_add,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card D)).eq_or_lt with h|h
  · exact h.symm.le.trans (Real.exp_pos _).le
  exact (Real.exp_log h).symm.le

set_option maxHeartbeats 2000000 in
/-- The same independent rows, joint input law and codes work at all groups.
They are chosen before any output law or conditioning event. -/
theorem regions [Nonempty G] {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, RegionWitness S t Y ε n := by
  have half := half_pos he
  obtain ⟨c,hc,prec⟩ := power_precision t
  obtain ⟨H,ev⟩ := integral_power h c hc ((ε/2)/2) (by positivity)
  have site := (Filter.eventually_all.mpr fun g =>
    Overlap.tagged_rows (D := Label I (S g)) (H * Fintype.card P)
      (blockV (S g) V) 1 zero_le_one half)
  have laws := Filter.eventually_all.mpr fun g => type_codes (Label A (S g)) half
  filter_upwards [ev,site,laws,eventually_gt_atTop 0] with n hn hsite law hpos
  obtain ⟨a,k,sz,mag,bits⟩ := prec n hpos
  obtain ⟨W,inst,α,N,count,hN,err⟩ := hn
  choose r hr hc using law
  obtain ⟨T,hT⟩ := cutoff (B := fun g => Label A (S g)) r
  choose b l sg li hz mass using fun g =>
    hsite g W count (Fin n → Label I (boundary S g)) (fun j => blockMap (S g) (N j))
      (fun j => block_bound (S g) (N j) (hN j))
      (traceOn S g) T (r g) (by simpa using hr g)
  have lift := shared_word S t u sz mag bits α N (fun x => err (transpose I n x))
    Y V hu r b l sg (fun g i j w h z => hz g i j z w h)
  have ww : ∀ e, score S t b e ≠ 0 → ∃ w : Fin n → ∀ p, A p,
      (∀ i, Y (w i) ≠ 0) ∧ ∀ g, l g (e g) ≤ r g (fun i (p : ↥(S g)) => w i p.val) := by
    intro x hx
    obtain ⟨w,ha,hb⟩ := lift x hx
    exact ⟨fun i p => w p i,fun i eq => ha (Finset.prod_eq_zero (Finset.mem_univ i) eq),hb⟩
  let E (g : G) : ℝ := n * penalty S I g + ε/2*n
  have mc (g) : (∑ i, if l g i < T then Real.exp (-(l g i : ℝ)) else 0) ≤
      Real.exp (E g) := by
    simpa only [one_mul,E,penalty] using
      (mass g).trans (boundary_mass (Label I (boundary S g)) n (ε/2))
  obtain ⟨K,hK⟩ := channel_of_words (D := fun g => GroupWord S I n g)
    (B := fun g => Label A (S g))
    (fun e => score S t b e ≠ 0) (fun a => Y a ≠ 0) (fun g x => x g)
    (fun g a p => a p.val) hpos l r hT E (ε/2) mc hc ww
  rw [show (fun g => E g + ε/2*n) = fun g => (n:ℝ) * (penalty S I g + ε) by
    funext g; unfold E; ring] at hK
  exact ⟨b,K,sg,li,hK⟩

end
end Eto.Incidence
