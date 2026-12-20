import Divisibility
import LiftOrder

/-! A common large modulus can be arbitrary. The approximating arrays
must be integral. Real local maps producing those arrays are unrestricted. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {d q r k m b c l : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ} {g : GroupAt P d → ℤ}

def Congruent (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, ∃ (k : ℕ) (R : ℤ),
    2^(L*(q+k)) ≤ R ∧ Via t u q (2^(q/r)) (Residue k R)

set_option maxHeartbeats 750000 in
theorem residue_test {R : ℤ} (hv : Via t u q r (Residue k R)) (hk : k < l) (sz : 2^l ≤ R) (h : Blind u q r m g)
    (hd : 0 < d) (hb : Fintype.card (GroupAt P d) ≤ 2^b) (hc : ∀ s, |g s| ≤ 2^c)
    (gap : d + b + c + (k+1)*d < l*(m+1)) : test (power t q) g := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,a,N,cnt,rel,decode⟩ := hv
  rw [decode]
  apply test_pull _ N
  apply test_combo
  intro j x
  by_cases nz : ∃ y, power u q y ≠ 0
  · let Y (i : Fin d) (z : Entry K) := ∑ w, f (j i) w * pull (M w) (power u q) z
    let v (σ : GroupAt P d) (i : Fin d) := V (j i) (rep σ x i)
    let y (σ : GroupAt P d) (i : Fin d) := Y i (rep σ x i)
    have van : (∑ σ, g σ * ∏ i, v σ i) = 0 := by
      apply residue_truncate g v y (fun σ i => rel (j i) (rep σ x i)) hb hc sz gap
      intro S hs
      exact mixed_vanish nz h M cnt (fun i => f (j i))
        (fun i z => (V (j i) z : ℝ) - Y i z) S hs x
    change (∑ σ, (g σ : ℝ) * ∏ i, (v σ i : ℝ)) = 0
    exact_mod_cast van
  push Not at nz
  have eq (w z) : V w z = 0 := by
    have e := rel w z
    simp only [pull,nz,zero_mul,sum_const_zero,mul_zero] at e
    exact residue_zero e ((pow_lt_pow_right₀ (by norm_num) hk).trans_le sz)
  simp [eq,zero_pow hd.ne']

variable [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]

theorem bounded_of_congruent (h : Congruent t u) : BoundedBand t u := by
  intro r a hr
  let B := (letters I+2)*Fintype.card P
  filter_upwards [h r ((B+a+2)*r) hr,eventually_gt_atTop 0] with q hq hpos d hd g hg
  obtain ⟨k,R,sz,hk⟩ := hq
  by_contra! cap
  obtain ⟨blind,x,hx⟩ := hg
  have hd' := lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) hd.1
  have gt : k < (B+a+2)*r*(q+k) :=
    lt_of_lt_of_le (by omega : k < q+k) (Nat.le_mul_of_pos_left _ (by positivity))
  exact hx (test_power t (residue_test hk gt sz blind hd' (perm_card (P := P) hd.2)
    cap (budget hr hpos B a k d)) x)

end
end Eto.Lift
