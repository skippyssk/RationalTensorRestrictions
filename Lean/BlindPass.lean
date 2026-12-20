import Transport
import Push

/-! Bounded permutation witnesses are incompatible with the transferred forms.
The extra height pays for summing over the permutation group. -/

namespace Eto.PermTest

open Filter Eto.Trains OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] {d : ℕ}

set_option maxHeartbeats 600000 in
theorem reject {g : GroupAt P d → ℤ} {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    {r q l : ℕ} (hr : 0 < r) (hd : d ≤ 2^(letters I*q)) (hg : ∀ σ, |g σ| ≤ 2^l)
    {C : Type} [Fintype C] (M : C → SiteMatrices I J q)
    (h : Forms (tpow t q) (fun a => contract u (M a)) (q/(r*r))
      (l+(letters I*Fintype.card P)*q*d) d) :
    ¬ Witness t u q (2^(q/r)) (d/r) g := by
  rintro ⟨blind, x, nonzero⟩
  obtain ⟨U, sz, stable, check⟩ := h
  let w : GroupAt P d → Fin d → Words I q := fun σ => act σ x
  have bound := push_bound w g hg (perm_card (P := P) hd)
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
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

theorem bounded_perm (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (r a : ℕ) (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, ∀ g : GroupAt P (degree I q) → ℤ,
      Witness t u q (2^(q/r)) (degree I q/r) g →
      ∃ σ, (2:ℤ)^(a*q*degree I q) < |g σ| := by
  filter_upwards [simultaneous h (a+letters I*Fintype.card P) (r*r) (by positivity)] with q hq
  obtain ⟨C, fC, M, go⟩ := hq
  have forms := (go (degree I q) Fintype.card_pos).1
  rw [add_mul, add_mul] at forms
  intro g witness
  by_contra! hg
  exact reject hr (degree_le I q) hg M forms witness

end Eto.PermTest

#print axioms Eto.PermTest.reject
#print axioms Eto.PermTest.bounded_perm
