import FibrePrime

/-! At a fixed rate, one block length recurring at arbitrarily large primes is enough. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def Recurs (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ q a : ℕ, s*(a+1) ≤ q ∧
    ∀ B : ℕ, ∃ p : ℕ, Nat.Prime p ∧ B ≤ p ∧ Over t u q (2^a) (ZMod p)

def EventuallyAll (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ q a : ℕ, s*(a+1) ≤ q ∧
    ∀ᶠ p : ℕ in atTop, Nat.Prime p → Over t u q (2^a) (ZMod p)

theorem recurs_of_all (h : EventuallyAll t u) : Recurs t u := by
  intro s hs
  obtain ⟨q,a,hq,all⟩ := h s hs
  obtain ⟨B,hB⟩ := eventually_atTop.1 all
  refine ⟨q,a,hq,fun N => ?_⟩
  obtain ⟨p,le,prime⟩ := Nat.exists_infinite_primes (max B N)
  exact ⟨p,prime,(le_max_right _ _).trans le,hB p ((le_max_left _ _).trans le) prime⟩

theorem uniform_of_recurs (h : Recurs t u) : Uniform t u := by
  intro s hs
  obtain ⟨q,a,hq,all⟩ := h s hs
  refine ⟨q,lt_of_lt_of_le (by positivity) hq, fun L => ?_⟩
  obtain ⟨p,prime,sz,hp⟩ := all (2^(L*q))
  refine ⟨Unit,inferInstance,fun _ => p,fun _ => a,fun _ => q,fun _ => 1,
    fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,?_,
    fun _ => ⟨by change 1 ≤ (p:ℤ); exact_mod_cast prime.one_le,one_mul _,hq,direct_of_residue hp⟩⟩
  simp only [prod_const,card_univ,Fintype.card_unit,pow_one]
  exact_mod_cast sz

variable [∀ p,Fintype (I p)] [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem all_of_exact
    (h : ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) : EventuallyAll t u := by
  intro s hs
  have he : 0 < Real.log 2 / (2*((2*s:ℕ):ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨q,hq,le⟩ := ((fullMasks_of_exact h _ he).and (eventually_ge_atTop (2*s))).exists
  obtain ⟨C,fC,M,cnt,_,test⟩ := hq
  have hs' : 0 < 2*s := by omega
  have price : s*(q/(2*s)+1) ≤ q := by
    have e := Nat.mul_div_le q (2*s)
    nlinarith
  obtain ⟨d,hd,ac⟩ := reduce_solution M (bit_limit hs' le cnt) ((integral_span_iff _ _).mp test)
  refine ⟨q,q/(2*s),price,?_⟩
  filter_upwards [eventually_gt_atTop d] with p hp prime
  exact ac p ((prime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hd h).not_gt hp)).symm)

theorem exact_iff_recurs (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Recurs t u :=
  ⟨fun h => recurs_of_all (all_of_exact h),
    fun h => (exact_iff_uniform ht hu).mpr (uniform_of_recurs h)⟩

theorem exact_iff_almost_all (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0) :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ EventuallyAll t u :=
  ⟨all_of_exact,fun h => (exact_iff_recurs ht hu).mpr (recurs_of_all h)⟩

theorem separating_of_failure (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (h : Accumulating t u) (bad : ¬ Recurs t u) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ∧
      ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) :=
  ⟨dyadic_of_accumulating ht hu h,fun e => bad ((exact_iff_recurs ht hu).mp e)⟩

end
end Eto.Fibres
