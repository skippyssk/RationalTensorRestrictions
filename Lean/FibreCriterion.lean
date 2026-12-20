import FibreWindow

/-! An actual prime-field comparison with integer decoding. The modulus range is the only change. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ i,Fintype (I i)]

theorem across_of_windows (h : Windows t u) : Across t u := by
  intro r L hr
  let k := bits t u
  filter_upwards [h r (1+L*(1+k)) hr,eventually_gt_atTop 0] with q hq hpos
  obtain ⟨p,prime,lo,hi⟩ := Nat.bertrand (2^(L*(q+k*q))) (by positivity)
  have le : p ≤ 2^((1+L*(1+k))*q) := by
    apply hi.trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact ⟨k*q,reader_mod prime (hq p prime le) lo.le⟩

theorem fixed_of_unlimited (h : Unlimited t u) : Fixed t u := by
  intro r hr
  filter_upwards [h r hr] with q hq
  intro L
  obtain ⟨p,prime,sz,h⟩ := hq (2^(L*(q+bits t u*q)))
  exact ⟨_,reader_mod prime h sz⟩

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem unlimited_of_exact
    (h : ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) : Unlimited t u := by
  intro r hr
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [fullMasks_of_exact h _ he,eventually_ge_atTop r] with q hq le
  obtain ⟨C,fC,M,cnt,_,test⟩ := hq
  obtain ⟨d,hd,ac⟩ := reduce_solution M (bit_limit hr le cnt) ((integral_span_iff _ _).mp test)
  intro B
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (d+1+B)
  have ne : ¬ p ∣ d := fun dv => (show d < p by omega).not_ge (Nat.le_of_dvd hd dv)
  exact ⟨p,prime,by omega,direct_reader (ac p ((prime.coprime_iff_not_dvd.mpr ne).symm)) p⟩

theorem dyadic_iff_windows (hu : ∃ x, u x ≠ 0) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Windows t u :=
  ⟨fun h => window_of_uniform_mod (dyadic_iff_uniform.mp h),
    fun h => (dyadic_iff_across hu).mpr (across_of_windows h)⟩

theorem exact_iff_unlimited (hu : ∃ x, u x ≠ 0) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Unlimited t u :=
  ⟨unlimited_of_exact,fun h => (exact_iff_fixed hu).mpr (fixed_of_unlimited h)⟩

theorem window_gap (hu : ∃ x, u x ≠ 0) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Windows t u → Unlimited t u) := by
  rw [dyadic_iff_windows hu,exact_iff_unlimited hu]

omit [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)] in
theorem bound_reader {g : GroupAt P d → ℤ} (hu : ∃ x, u x ≠ 0)
    (hr : 0 < r) (hq : 0 < q) (hd : 0 < d)
    (limit : d ≤ 2^((letters I+2)*q)) (bad : Witness t u q (2^(q/r)) (d/r) g) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → Reads t u q (2^(q/r)) p p → p < B := by
  obtain ⟨blind,x,hx⟩ := bad
  obtain ⟨c,cap⟩ := common_cap g
  let A := (letters I+2)*Fintype.card P
  let k := bits t u*q
  refine ⟨2^((A+c+2)*r*(q+k)),?_⟩
  intro p prime read
  by_contra! big
  have bv (s) : |g s| ≤ 2^(c*q*d) :=
    (cap s).trans (pow_le_pow_right₀ (by norm_num) ((Nat.le_mul_of_pos_right _ hq).trans
      (Nat.le_mul_of_pos_right _ hd)))
  exact hx (test_power t (shared_test hu (reader_mod prime read big) blind
    (perm_card (P := P) limit) bv (budget hr hq A c k d)) x)

theorem finite_windows (hu : ∃ x, u x ≠ 0)
    (h : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    ∃ r : ℕ, 0 < r ∧ ∀ L : ℕ, ∀ᶠ q : ℕ in atTop,
      (∀ p : ℕ, p.Prime → p ≤ 2^(L*q) → Reads t u q (2^(q/r)) p p) ∧
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → Reads t u q (2^(q/r)) p p → p < B) := by
  obtain ⟨r,hr,bad⟩ := PermTest.height_diverges h fail
  refine ⟨r,hr,fun L => ?_⟩
  filter_upwards [(dyadic_iff_windows hu).mp h r L hr,bad 0,eventually_gt_atTop 0] with q good hp hq
  obtain ⟨g,hg⟩ := hp.1
  refine ⟨good,bound_reader hu hr hq (show 0 < degree I q from Fintype.card_pos) ?_ hg⟩
  change Fintype.card (Words I q) ≤ _
  rw [Fintype.card_congr (pack I q)]
  apply (pad_size I q).trans
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right q (Nat.le_add_right _ _))

end
end Eto.Fibres
