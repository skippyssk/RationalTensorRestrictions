import FibrePrices
import PoolOrder

/-! Many independent local restrictions suffice when their total logarithmic precision per copy is unbounded. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p,Fintype (I p)]

theorem across_of_accumulating (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : Accumulating t u) : Across t u := by
  obtain ⟨k,cap⟩ := common_cap t
  intro r L hr
  let z := 8*r*Fintype.card (Entry I)+1
  obtain ⟨Q,hQ,h⟩ := h (8*r) (L*(1+k)*z) (by positivity)
  filter_upwards [eventually_ge_atTop (z*Q+2*r*Fintype.card (Entry J)*(z*Q))] with n hn
  exact from_menu ht hu cap hr hQ (by unfold z; omega : 0 < z) (Nat.le_succ _) h hn

theorem fixed_of_uniform (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : Uniform t u) : Fixed t u := by
  obtain ⟨k,cap⟩ := common_cap t
  intro r hr
  let z := 8*r*Fintype.card (Entry I)+1
  obtain ⟨Q,hQ,h⟩ := h (8*r) (by positivity)
  filter_upwards [eventually_ge_atTop (z*Q+2*r*Fintype.card (Entry J)*(z*Q))] with n hn
  intro L
  exact from_menu ht hu cap hr hQ (by unfold z; omega : 0 < z) (Nat.le_succ _) (h _) hn

omit [∀ p,Fintype (I p)] in
theorem all_direct [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (eq : ∃ b : C → ℚ, ∀ x, ((tpow t q x : ℤ):ℚ) = ∑ i, b i*(contract u (M i) x:ℚ)) :
    Direct t u q r R := by
  obtain ⟨b,hb⟩ := eq
  refine ⟨C,inferInstance,fun i => fromInt (M i),fun _ i => (b i:ℝ),hc,?_⟩
  intro _ x
  refine ⟨0,?_⟩
  have e := congrArg (fun z : ℚ => (z:ℝ)) (hb ((pack I q).symm x))
  push_cast at e
  simp only [fromInt_apply,target,e]
  simp

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem uniform_of_exact
    (h : ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) : Uniform t u := by
  intro s hs
  have he : 0 < Real.log 2 / (2*((2*s:ℕ):ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨q,hq,le⟩ := ((fullMasks_of_exact h _ he).and (eventually_ge_atTop (2*s))).exists
  obtain ⟨C,fC,M,cnt,_,test⟩ := hq
  have hs' : 0 < 2*s := by omega
  have price : s*(q/(2*s)+1) ≤ q := by
    have e := Nat.mul_div_le q (2*s)
    nlinarith
  refine ⟨q,by omega,fun L =>
    ⟨Unit,inferInstance,fun _ => 2^(L*q),fun _ => q/(2*s),fun _ => q,fun _ => 1,
      fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,by simp,
      fun _ => ⟨one_le_pow₀ (by norm_num),one_mul _,price,?_⟩⟩⟩
  exact all_direct M (bit_limit hs' le cnt) ((integral_span_iff _ _).mp test)

theorem dyadic_of_accumulating (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : Accumulating t u) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) :=
  (dyadic_iff_across hu).mpr (across_of_accumulating ht hu h)

theorem exact_iff_uniform (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Uniform t u :=
  ⟨uniform_of_exact,fun h => (exact_iff_fixed hu).mpr (fixed_of_uniform ht hu h)⟩

theorem separating_pair (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : Accumulating t u) (bad : ¬ Uniform t u) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ∧
      ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) :=
  ⟨dyadic_of_accumulating ht hu h,fun e => bad (uniform_of_exact e)⟩

end
end Eto.Fibres
