import OrbitTest
import SinglePower

/-! Independent letters of a word give one local transformation at the long power. -/
namespace Eto.Trains
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section
variable {P : Type} {I J : P → Type} {d q : ℕ}

def paste (w : Fin d → SiteMatrices I J q) : SiteMatrices I J (d*q) :=
  fun p a b => ∏ i, w i p (group d q _ a i) (group d q _ b i)

theorem grouped (t : (∀ p,I p) → ℤ) (a : Words I (d*q)) :
    tpow (tpow t q) d (group d q _ a) = tpow t (d*q) a := by
  simp only [tpow_apply]
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin d × Fin q ≃ Fin (d*q)),Fintype.prod_prod_type]
  rfl

variable [Fintype P] [DecidableEq P] [∀ p,Fintype (J p)]

theorem paste_eq (u : (∀ p,J p) → ℤ) (w : Fin d → SiteMatrices I J q)
    (a : Words I (d*q)) :
    value (contract u) w (group d q _ a) = contract u (paste w) a := by
  unfold value sequence contract
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (group d q _) _ _ fun b => ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · exact (grouped u b).symm
  · unfold paste
    rw [Finset.prod_comm]
    rfl

variable [Nonempty P]

/-- Absorb each rational coefficient into one physical site. -/
theorem to_exact {n : ℕ} (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ)
    {W : Type} [Fintype W] (M : W → SiteMatrices I J n) (b : W → ℚ)
    (hb : ∀ a, ((tpow t n a : ℤ) : ℚ) = ∑ w, b w * (contract u (M w) a : ℚ)) :
    ExactAt (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) n (Fintype.card W) := by
  let p₀ := Classical.arbitrary P
  refine ⟨W,inferInstance,fun j p a s => (if p = p₀ then b j else 1) * (M j p a s : ℚ),
    le_rfl,fun a => ?_⟩
  have hv := hb a
  simp only [tpow_apply,contract,Int.cast_sum, Int.cast_prod, Int.cast_mul] at hv
  rw [hv]
  simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
      Finset.mul_sum,mul_assoc]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
    congrArg (b j * ·) (mul_comm _ _)

theorem packets_exact (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) {B : Type} [Fintype B]
    (w : B → Fin d → SiteMatrices I J q) (c : B → ℚ)
    (eq : ∀ a, ((tpow (tpow t q) d a : ℤ) : ℚ) = ∑ b, c b * packet (contract u) (w b) a)
    {m : ℕ} (cap : ∀ b, (orbit (w b)).card ≤ m) :
    ExactAt (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) (d*q) ((Fintype.card B * m : ℕ) : ℝ) := by
  let V := Σ b, ↥(orbit (w b))
  let M (v : V) := paste v.2.val
  have cnt : Fintype.card V ≤ Fintype.card B * m := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun b => (orbit (w b)).card) m
      (fun b _ => cap b)
  refine (to_exact t u M (fun v => c v.1) ?_).mono (Nat.cast_le.mpr cnt)
  intro a
  rw [← grouped,eq,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [packet,← Finset.sum_attach,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [paste_eq]

end
end Eto.Trains
#print axioms Eto.Trains.packets_exact
