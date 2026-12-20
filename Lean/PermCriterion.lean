import Polarize
import BlindPass

/-! Compare pointwise products of fixed one-copy functions with transported colors.
No transformations of the physical tensor spaces occur in the criterion itself. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {d q r : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

open Filter

theorem nonzero_row (f : (Fin d → Words I q) → ℤ)
    (nz : ∑ z, f z * tpow (tpow t q) d z ≠ 0) :
    ∃ x, (∑ σ : GroupAt P d, f (act σ x) * row t x σ) ≠ 0 := by
  by_contra! bad
  have e : (∑ x, ∑ σ : GroupAt P d, f (act σ x) * row t x σ) = 0 := sum_eq_zero (fun x _ => bad x)
  rw [sum_comm] at e
  let F (x : Fin d → Words I q) := f x * tpow (tpow t q) d x
  have z (σ : GroupAt P d) : (∑ x, f (act σ x) * row t x σ) = ∑ x, F x := by
    simp only [row_eq]
    exact Equiv.sum_comp (turn I q σ) F
  simp_rw [z] at e
  rw [sum_const, card_univ, nsmul_eq_mul] at e
  exact (mul_ne_zero (Int.natCast_ne_zero.mpr Fintype.card_pos.ne') nz) e

def TestPass (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ᶠ n : ℕ in atTop,
    ¬ ∃ g : GroupAt P (degree I n) → ℤ, Witness t u n (2^(n/s)) (degree I n/s) g

theorem perm_of_separator {f : (Fin (degree I q) → Words I q) → ℤ}
    (sep : Separates t u r q f) :
    ∃ g : GroupAt P (degree I q) → ℤ, Witness t u q (2^(q/r)) (degree I q/r) g := by
  obtain ⟨x,nz⟩ := nonzero_row f sep.2.2
  exact ⟨fun σ => f (act σ x),blind_of_zero f sep.2.1 x,x,nz⟩

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem exact_iff_perm :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ TestPass t u := by
  constructor
  · intro h s hs
    apply Eventually.frequently
    filter_upwards [exact_forms h (s*s) (by positivity)] with n hn
    obtain ⟨C,fC,M,forms⟩ := hn
    rintro ⟨g,w⟩
    obtain ⟨k,hk⟩ := OAI.NumberTheory.EllipticRank.Star.Pump.fit g |>.exists
    have cap : ∀ σ, |g σ| ≤ 2^k := fun σ => by simpa using (hk 1).2 (fun _ => σ)
    exact reject hs (degree_le I n) cap M (forms _ Fintype.card_pos _) w
  · intro h
    apply exact_iff_sparse.mpr
    intro s hs
    exact (h s hs).mono fun n no ⟨_,sep⟩ => no (perm_of_separator sep)

theorem height_diverges
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ))) :
    ∃ r : ℕ, 0 < r ∧ ∀ a : ℕ, ∀ᶠ q : ℕ in atTop,
      (∃ g : GroupAt P (degree I q) → ℤ, Witness t u q (2^(q/r)) (degree I q/r) g) ∧
      (∀ g : GroupAt P (degree I q) → ℤ, Witness t u q (2^(q/r)) (degree I q/r) g →
        ∃ σ, (2:ℤ)^(a*q*degree I q) < |g σ|) := by
  obtain ⟨s,hs,bad⟩ := Trains.divergence h fail
  refine ⟨s,hs,fun a => ?_⟩
  filter_upwards [bad a,bounded_perm h s a hs] with q hp rejectAll
  obtain ⟨f,sep⟩ := hp.1
  exact ⟨perm_of_separator sep,rejectAll⟩

end
end Eto.PermTest

#print axioms Eto.PermTest.exact_iff_perm
#print axioms Eto.PermTest.height_diverges
