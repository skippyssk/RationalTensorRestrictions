import LiftForward

/-! # Two orders in one real approximation model -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section

theorem budget {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (B a k d : ℕ) :
    d + B*q*d + a*q*d + (k+1)*d < ((B+a+2)*r)*(q+k)*(d/r+1) := by
  have e : d < r*(d/r+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div d r
    have := Nat.mod_lt d hr
    omega
  calc
    _ ≤ (B+a+2)*(q+k)*d := by
      nlinarith [Nat.le_mul_of_pos_left d hq,Nat.zero_le (B*k*d),
        Nat.zero_le (a*k*d),Nat.zero_le (k*d)]
    _ < (B+a+2)*(q+k)*(r*(d/r+1)) := Nat.mul_lt_mul_of_pos_left e (by positivity)
    _ = _ := by ring

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
  [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] [∀ p,Nonempty (I p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

theorem bounded_of_nearby (h : Nearby t u) : BoundedBand t u := by
  intro r a hr
  let B := (letters I+2)*Fintype.card P
  filter_upwards [h r ((B+a+2)*r) hr,eventually_gt_atTop 0] with q hq hpos d hd g hg
  obtain ⟨k,hk⟩ := hq
  by_contra! cap
  obtain ⟨blind,x,hx⟩ := hg
  have hd' := lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) hd.1
  exact hx (test_power t (approx_test hk blind hd' (perm_card (P := P) hd.2)
    cap (budget hr hpos B a k d)) x)

omit [∀ p,Nonempty (I p)] in
theorem full_of_span (h : OnSpan t u) : FullBand t u := by
  intro r hr
  filter_upwards [h r hr] with q hq d hd
  rintro ⟨g,blind,x,hx⟩
  exact hx (test_power t (exact_test hq blind) x)

variable [Nonempty P] [∀ p,Nonempty (J p)]

theorem dyadic_iff_nearby :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Nearby t u :=
  ⟨fun h => nearby_of_points (Near.dyadic_iff_points.mp h),
    fun h => dyadic_iff_boundedBand.mpr (bounded_of_nearby h)⟩

theorem exact_iff_span :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ OnSpan t u :=
  ⟨span_of_exact,fun h => exact_iff_fullBand.mpr (full_of_span h)⟩

theorem gap_iff :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Nearby t u → OnSpan t u) := by
  rw [dyadic_iff_nearby,exact_iff_span]

end
end Eto.Lift
