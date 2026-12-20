import OAI.NumberTheory.EllipticRank.Star.Power.Punch
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
An integral restriction can isolate a single nonzero source coefficient at any
specified output position. Its inverse is needed only in the outer rational
coefficient. This works without a unit coefficient in the source.
-/

noncomputable section
namespace Eto

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.EllipticRank.Star

variable {S X Y : Type} [Fintype X] [Fintype Y]

private theorem basis_res [DecidableEq X] (L : Layout S X) (M : Layout S Y)
    (u : Y → ℤ) (y : Y) (i : X) :
    M.Res u L (fun x => if x = i then u y else 0) := by
  have h : L.Pure (fun x => if x = i then (1 : ℤ) else 0) :=
    Layout.pure_eq L.local_id (fun _ _ _ _ => L.refl ..)
  simpa only [mul_ite, mul_one, mul_zero] using
    Layout.res_pull_mul u (f := fun _ => y) (fun _ _ _ _ => M.refl ..) h

/-- Every available letter is a scalar times an integral restriction. -/
theorem letter_res {L : Layout S X} {M : Layout S Y} {u : Y → ℤ} {w : X → ℚ}
    (hu : u ≠ 0) (hv : Pump.Letter M u L w) :
    ∃ (d : ℚ) (z : X → ℤ), M.Res u L z ∧ ∀ x, w x = d * (z x : ℚ) := by
  classical
  obtain ⟨k,z,e,hz⟩ := hv
  rcases hz with h | ⟨i,hi⟩
  · exact ⟨((2 : ℚ)^k)⁻¹, z, h, fun x => by rw [e, div_eq_mul_inv, mul_comm]⟩
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  have hq : (u y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  refine ⟨w i / u y, _, basis_res L M u y i, fun x => ?_⟩
  by_cases h : x = i
  · subst x
    simp [hq]
  · simp [e, hi x h, h]

/-- An arbitrary residual block has one such term per output position. -/
theorem tail_res (t : X → ℤ) (L : Layout S X) {M : Layout S Y} {u : Y → ℤ}
    (hu : u ≠ 0) :
    ∃ (d : X → ℚ) (z : X → X → ℤ), (∀ i, M.Res u L (z i)) ∧
      (∀ x, (t x : ℚ) = ∑ i, d i * z i x) ∧ ∀ i, ∃ y, z i i = u y := by
  classical
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  have hq : (u y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  refine ⟨fun i => (t i : ℚ) / u y, fun i x => if x = i then u y else 0,
    basis_res L M u y, fun x => ?_, fun i => ⟨y, by simp⟩⟩
  rw [Finset.sum_eq_single x]
  · simp [hq]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

omit [Fintype X] in
/-- With at least one site the kernel can be written entirely as a product
of integral local matrices, absorbing any constant at one site. -/
theorem res_local [Fintype S] [Nonempty S] {L : Layout S X} {M : Layout S Y}
    {u : Y → ℤ} {z : X → ℤ} (h : M.Res u L z) :
    ∃ f : S → Y × X → ℤ, (∀ s, (M.prod L).At s (f s)) ∧
      ∀ x, z x = ∑ y, u y * ∏ s, f s (y,x) := by
  obtain ⟨k,hk,e⟩ := (M.res_iff L ..).mp h
  obtain ⟨f,hf,hk'⟩ := hk.factor_all
  exact ⟨f, hf, fun x => by simp only [e, hk']⟩

end Eto
