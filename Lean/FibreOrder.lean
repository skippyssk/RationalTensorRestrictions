import FibreTest

/-! The two quantitative tests differ by the position of a single precision quantifier. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def Fixed (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, ∀ L : ℕ, ∃ k,
    Shared t u q (2^(q/r)) k (L*(q+k))

theorem across_of_mod (h : Congruent t u) : Across t u := by
  intro r L hr
  filter_upwards [h r L hr] with q hq
  obtain ⟨k,R,sz,K,fK,C,D,fC,fD,M,V,f,a,N,hc,rel,dec⟩ := hq
  refine ⟨k,K,fK,D,fD,V,a,N,Unit,inferInstance,fun _ => R,fun j x => (rel j x).1,
    dec,fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,by simpa using sz,
    fun _ => ⟨C,fC,M,f,hc,?_⟩⟩
  intro j x
  obtain ⟨z,hz⟩ := (rel j x).2
  refine ⟨z,?_⟩
  simpa using hz

theorem common_cap {A : Type} [Fintype A] (v : A → ℤ) :
    ∃ k : ℕ, ∀ i, |v i| ≤ 2^k := by
  let k := ∑ i, (v i).natAbs
  refine ⟨k,fun i => ?_⟩
  have h : (v i).natAbs ≤ (2:ℕ)^k :=
    (single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (Nat.lt_two_pow_self (n := k)).le
  simpa using (show ((v i).natAbs : ℤ) ≤ (2:ℤ)^k by exact_mod_cast h)

theorem fixed_of_span (h : OnSpan t u) : Fixed t u := by
  intro r hr
  filter_upwards [h r hr] with q hq
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,a,N,hc,rel,dec⟩ := hq
  obtain ⟨k,cap⟩ := common_cap (fun x : D × Entry K => V x.1 x.2)
  intro L
  refine ⟨k,K,fK,D,fD,V,a,N,Unit,inferInstance,fun _ => 2^(L*(q+k)),fun j x => cap (j,x),
    dec,fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,by simp,
    fun _ => ⟨C,fC,M,f,hc,?_⟩⟩
  intro j x
  refine ⟨0,?_⟩
  rw [show (V j x : ℝ) = _ from rel j x]
  simp

variable [∀ p,Fintype (I p)] [∀ p,Nonempty (I p)]

omit [∀ p, Nonempty (I p)] in
theorem bounded_of_across (hu : ∃ x, u x ≠ 0) (h : Across t u) : BoundedBand t u := by
  intro r a hr
  let B := (letters I+2)*Fintype.card P
  filter_upwards [h r ((B+a+2)*r) hr,eventually_gt_atTop 0] with q hq hpos d hd g hg
  obtain ⟨k,hv⟩ := hq
  by_contra! cap
  obtain ⟨blind,x,hx⟩ := hg
  exact hx (test_power t (shared_test hu hv blind (perm_card (P := P) hd.2)
    cap (budget hr hpos B a k d)) x)

theorem full_of_fixed (hu : ∃ x, u x ≠ 0) (h : Fixed t u) : FullBand t u := by
  intro r hr
  let B := (letters I+2)*Fintype.card P
  filter_upwards [h r hr,eventually_gt_atTop 0] with q hq hpos d hd
  rintro ⟨g,blind,x,hx⟩
  obtain ⟨c,cap⟩ := common_cap g
  obtain ⟨k,hv⟩ := hq ((B+c+2)*r)
  have hd' := lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) hd.1
  have bound (s) : |g s| ≤ 2^(c*q*d) :=
    (cap s).trans (pow_le_pow_right₀ (by norm_num) ((Nat.le_mul_of_pos_right _ hpos).trans
      (Nat.le_mul_of_pos_right _ hd')))
  exact hx (test_power t (shared_test hu hv blind (perm_card (P := P) hd.2)
    bound (budget hr hpos B c k d)) x)

variable [Nonempty P] [∀ p,Nonempty (J p)]

theorem dyadic_iff_across (hu : ∃ x, u x ≠ 0) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Across t u :=
  ⟨fun h => across_of_mod (dyadic_iff_congruent.mp h),
   fun h => dyadic_iff_boundedBand.mpr (bounded_of_across hu h)⟩

theorem exact_iff_fixed (hu : ∃ x, u x ≠ 0) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Fixed t u :=
  ⟨fun h => fixed_of_span (exact_iff_span.mp h),
   fun h => exact_iff_fullBand.mpr (full_of_fixed hu h)⟩

theorem change_order (hu : ∃ x, u x ≠ 0) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Across t u → Fixed t u) := by
  rw [dyadic_iff_across hu,exact_iff_fixed hu]

end
end Eto.Fibres
