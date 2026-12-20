import PermCriterion

/-! # Permutation tests over an interval of degrees -/

namespace Eto.PermTest
open Filter Trains OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  {t : (∀ p, I p) → ℤ} {u : (∀ p, J p) → ℤ}

def Band (I : P → Type) [∀ p, Fintype (I p)] (q d : ℕ) : Prop :=
  degree I q ≤ d ∧ d ≤ 2^((letters I+2)*q)

def BoundedBand (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ) : Prop :=
  ∀ r a : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, Band I q d →
    ∀ g : GroupAt P d → ℤ, Witness t u q (2^(q/r)) (d/r) g →
      ∃ σ, (2:ℤ)^(a*q*d) < |g σ|

def FullBand (t : (∀ p, I p) → ℤ) (u : (∀ p, J p) → ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, Band I q d →
    ¬ ∃ g : GroupAt P d → ℤ, Witness t u q (2^(q/r)) (d/r) g

set_option maxHeartbeats 600000 in
theorem reject_band {d r q l : ℕ} {g : GroupAt P d → ℤ}
    (hr : 0 < r) (hd : Band I q d) (hg : ∀ σ, |g σ| ≤ 2^l)
    {C : Type} [Fintype C] (M : C → SiteMatrices I J q)
    (h : Forms (tpow t q) (fun a => contract u (M a)) (q/(r*r))
      (l+((letters I+2)*Fintype.card P)*q*d) d) :
    ¬ Witness t u q (2^(q/r)) (d/r) g := by
  rintro ⟨blind, x, nonzero⟩
  obtain ⟨U, sz, stable, check⟩ := h
  let w : GroupAt P d → Fin d → Words I q := fun σ => act σ x
  have bound := push_bound w g hg (perm_card (P := P) hd.2)
  have kill (c : Fin d → C) (hc : c ∈ U) :
      ∑ y, push w g y * Trains.sequence (fun i => contract u (M (c i))) y = 0 := by
    rw [push_dot w g]
    have cost : (orbit c).card ≤ U.card := small_orbit id stable hc
    have sparse : Sparse c (2^(q/r)) (d/r) :=
      few_of_small c ((cost.trans sz).trans_lt (few_budget hr))
    exact vanishing blind M c sparse x
  have result := check (push w g) bound kill
  rw [push_dot w g] at result
  apply nonzero
  simp only [row_eq]
  exact result

variable [Nonempty P] [∀ p, Nonempty (I p)]

theorem boundedBand_of_dyadic
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ))) :
    BoundedBand t u := by
  intro r a hr
  filter_upwards [simultaneous h (a+(letters I+2)*Fintype.card P) (r*r) (by positivity)]
    with q hq d hd g witness
  obtain ⟨C, fC, M, go⟩ := hq
  have dp : 0 < degree I q := Fintype.card_pos
  have forms := (go d (dp.trans_le hd.1)).1
  rw [add_mul, add_mul] at forms
  by_contra! hg
  exact reject_band hr hd hg M forms witness

variable [∀ p, Nonempty (J p)]

theorem exact_iff_fullBand :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ FullBand t u := by
  constructor
  · intro h r hr
    filter_upwards [exact_forms h (r*r) (by positivity)] with q hq d hd
    obtain ⟨C, fC, M, forms⟩ := hq
    rintro ⟨g,w⟩
    obtain ⟨k,hk⟩ := OAI.NumberTheory.EllipticRank.Star.Pump.fit g |>.exists
    have cap : ∀ σ, |g σ| ≤ 2^k := fun σ => by simpa using (hk 1).2 (fun _ => σ)
    have dp : 0 < degree I q := Fintype.card_pos
    exact reject_band hr hd cap M (forms d (dp.trans_le hd.1) _) w
  · intro h
    apply exact_iff_perm.mpr
    intro r hr
    apply Eventually.frequently
    filter_upwards [h r hr] with q hq
    exact hq (degree I q) ⟨le_rfl, (degree_le I q).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.mul_le_mul_right q (Nat.le_add_right _ _)))⟩

end Eto.PermTest

#print axioms Eto.PermTest.reject_band
#print axioms Eto.PermTest.boundedBand_of_dyadic
#print axioms Eto.PermTest.exact_iff_fullBand
