import OrbitMaps
import TrainExact
import SymmetricBound

/-!
# An all-site criterion using a different word for each symmetric test

One degree equal to the dimension of the q-block tensor space suffices.
All price bounds below count the individual physical local transformations.
-/
namespace Eto.Trains
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open Eto.Rebuild (Symmetric symmetric_bound_four)
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
    {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

theorem at_degree {q d m : ℕ} (sz : Fintype.card (Words I q) ≤ d)
    (h : Detects (tpow t q) (contract (I := I) (q := q) u) d m (fun _ => True)) :
    ExactAt (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) (d*q) ((4^d*m : ℕ) : ℝ) := by
  classical
  let U := {w : Fin d → SiteMatrices I J q // (orbit w).card ≤ m}
  let v (x : Fin d → Words I q) := ((tpow (tpow t q) d x : ℤ) : ℚ)
  let R (w : U) := packet (contract u) w.val
  have hv : Symmetric v := fun a σ =>
    congrArg (Int.cast (R := ℚ)) (Equiv.prod_comp σ (fun i => tpow t q (a i)))
  have test (f : (Fin d → Words I q) → ℤ) (inv : Symmetric f)
      (hz : ∀ w, ∑ x, (f x : ℚ) * R w x = 0) : ∑ x, (f x : ℚ) * v x = 0 := by
    have e := h f (fun σ x => inv x σ) trivial (fun w hw =>
      packet_orthogonal _ w f (fun σ x => inv x σ) (hz ⟨w,hw⟩))
    unfold v
    exact_mod_cast e
  obtain ⟨B,fb,r,c,cnt,eq⟩ := symmetric_bound_four R v
    (fun w x σ => packet_perm _ _ x σ) hv test sz
  exact (packets_exact t u (fun b => (r b).val) c eq (fun b => (r b).property)).mono
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ cnt))

def degree (I : P → Type) [∀ p,Fintype (I p)] (q : ℕ) := Fintype.card (Words I q)

def CheckAt (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (r q : ℕ)
    (allowed : ((Fin (degree I q) → Words I q) → ℤ) → Prop) :=
  Detects (tpow t q) (contract (I := I) (q := q) u) (degree I q)
    (2^(q/r * degree I q)) allowed

/-- Infinitely many successful q for each rate are sufficient. -/
def AllHeights (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ᶠ q : ℕ in atTop, CheckAt t u r q (fun _ => True)

private theorem budget {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ q : ℕ, 2*r ≤ q → ∀ d : ℕ,
      ((4^d * 2^(q/r*d) : ℕ) : ℝ) ≤ Real.exp (ε*((d*q : ℕ) : ℝ)) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/ε)
  have rp : (0:ℝ) < r := lt_trans (by positivity) hr
  have rp' : 0 < r := by exact_mod_cast rp
  refine ⟨r,rp',fun q hq d => ?_⟩
  have main : (2:ℝ)+((q/r : ℕ) : ℝ) ≤ ε*q := by
    have a : (2:ℝ)*r ≤ q := by exact_mod_cast hq
    have b : ((q/r : ℕ) : ℝ)*r ≤ q := by exact_mod_cast Nat.div_mul_le_self q r
    rw [← mul_le_mul_iff_left₀ rp,add_mul,mul_right_comm ε,mul_comm ε]
    have c : (2:ℝ) ≤ (r:ℝ)*ε := ((div_lt_iff₀ he).mp hr).le
    exact (add_le_add a b).trans ((two_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right c (by positivity)))
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add,← add_mul,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
  have two : 2 ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  refine (pow_le_pow_left₀ (by norm_num) two _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right main (Nat.cast_nonneg d)).trans_eq (by ring)

variable [∀ p,Nonempty (I p)]

theorem bounded_checks
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)))
    (r a : ℕ) (hr : 0 < r) :
    ∀ᶠ q : ℕ in atTop, CheckAt t u r q (short (a*q*degree I q)) := by
  filter_upwards [simultaneous h a r hr] with q hq
  obtain ⟨W,fw,M,go⟩ := hq
  exact detects_of_forms M (go (degree I q) Fintype.card_pos).1

theorem exact_of_heights (h : AllHeights t u) :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) := by
  apply exact_iff_single.mpr
  intro ε he
  obtain ⟨r,hr,cost⟩ := budget he
  obtain ⟨q,hq,check⟩ := ((h r hr).and_eventually (eventually_ge_atTop (2*r))).exists
  have dpos : 0 < degree I q := Fintype.card_pos
  refine ⟨degree I q * q, Nat.mul_pos dpos (by omega),?_⟩
  exact (at_degree (t := t) (u := u) le_rfl hq).mono (cost q check _)

variable [∀ p,Nonempty (J p)]

theorem exact_iff_heights :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ AllHeights t u := by
  refine ⟨fun h r hr => Filter.Eventually.frequently ?_,exact_of_heights⟩
  filter_upwards [exact_forms h r hr] with q hq
  obtain ⟨W,fw,M,go⟩ := hq
  exact detects_all M (go (degree I q) Fintype.card_pos)

end Eto.Trains
#print axioms Eto.Trains.at_degree
#print axioms Eto.Trains.bounded_checks
#print axioms Eto.Trains.exact_iff_heights
