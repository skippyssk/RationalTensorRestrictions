import EmpiricalChannel

/-! # Uniform entropy transfer before the weights or output laws are chosen -/
namespace Eto.Joint
open scoped Classical
open Filter Eto.Gibbs Eto.Support
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]

def CoordinateWitness (t : (∀ p,I p) → ℤ) (Y : (∀ p,A p) → ℂ)
    (ε : ℝ) (n : ℕ) : Prop :=
  ∃ (b : ∀ p, (Fin n → I p) → (Fin n → I p) → ℤ)
    (K : Grid I n → (∀ p,A p) → ℝ),
    (∀ p i x, |b p i x| ≤ 1) ∧
    (∀ p, LinearIndependent ℚ (fun i x => (b p i x : ℚ))) ∧
    Witness (fun e => tested t b e ≠ 0) (fun a => Y a ≠ 0)
      (fun p x => x p) (fun p a => a p) K n (fun _ => ε*n)

set_option maxHeartbeats 1100000 in
theorem universal {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (Y : (∀ p,A p) → ℂ) (V : ∀ p, A p → J p → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ a, Y a * ∏ p, V p (a p) (y p))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, CoordinateWitness t Y ε n := by
  have half := half_pos he
  have laws := Filter.eventually_all.mpr fun p => type_codes (A p) half
  filter_upwards [transfer h Y V hu 1 zero_le_one half, laws,
    eventually_gt_atTop 0] with n tr law hn
  choose r hr hc using law
  obtain ⟨T,hT⟩ := cutoff r
  obtain ⟨b,l,sg,li,wt,support⟩ := tr T r (fun p => by simpa using hr p)
  have ww : ∀ x : Grid I n, tested t b x ≠ 0 → ∃ w : Fin n → ∀ p, A p,
      (∀ i, Y (w i) ≠ 0) ∧ ∀ p, l p (x p) ≤ r p (fun i => w i p) := by
    intro x hx
    obtain ⟨w,ha,hb⟩ := support x hx
    exact ⟨fun i p => w p i,fun i eq => ha (Finset.prod_eq_zero (Finset.mem_univ i) eq),hb⟩
  obtain ⟨K,hK⟩ := channel_of_words (fun e => tested t b e ≠ 0) (fun a => Y a ≠ 0)
    (fun p x => x p) (fun p a => a p) hn l r hT (fun _ => ε/2*n) (ε/2)
    (fun p => by simpa using wt p) hc ww
  rw [show ε/2*n + ε/2*n = ε*n by ring] at hK
  exact ⟨b,K,sg,li,hK⟩

end
end Eto.Joint
