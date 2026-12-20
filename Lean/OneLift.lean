import BlockPrices

/-! A fixed format suffices in the forward construction. In the reverse
direction even the format can vary with the precision request. -/
namespace Eto.Lift
open PermTest Trains Finset Filter Near OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {C : Type} {q r k l : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

theorem integral_finite [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ 2^r)
    (height : ∀ x, ∑ i, |contract u (M i) x| ≤ 2^k)
    (sp : Near.Split (fun i => contract u (M i)) (tpow t q) l) :
    FiniteLift t u q r (Fintype.card (Entry I)*q) k l := by
  let A := fun i => contract u (M i)
  obtain ⟨v,z,m,b,hv,hz,eq⟩ := sp
  have bv (x) := (hv.bound x).trans (height x)
  have bz (x) := (hz.bound x).trans (height x)
  obtain ⟨f,_,ev⟩ := hv
  obtain ⟨g,_,ez⟩ := hz
  let V : Option (Option C) → Words I q → ℤ := fun j => j.elim v (fun i => i.elim z A)
  let a : Option (Option C) → ℝ := fun j =>
    j.elim 1 (fun i => i.elim (2^m) (fun w => b w))
  let F : Option (Option C) → C → ℝ := fun j =>
    j.elim f (fun i => i.elim g (fun w w' => if w = w' then 1 else 0))
  refine ⟨Block I q,inferInstance,C,Option (Option C),inferInstance,inferInstance,
    fun i => fromInt (M i),fun j x => V j ((pack I q).symm x),F,a,idMap _,hc,pad_size I q,?_,?_⟩
  · intro j x
    simp only [fromInt_apply]
    rcases j with _ | (_ | w)
    · exact ⟨bv _,ev _⟩
    · exact ⟨bz _,ez _⟩
    · refine ⟨(single_le_sum (f := fun i => |contract u (M i) ((pack I q).symm x)|)
        (fun _ _ => abs_nonneg _) (mem_univ w)).trans (height _),?_⟩
      simp [F,V,A,ite_mul]
  · funext x
    rw [pull_id]
    simp only [power,eq,Fintype.sum_option,V,a,Option.elim_some,Option.elim_none,A,
      Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,one_mul]
    ring

theorem single_of_points (h : TwoPoints t u) : SingleLift t u := by
  intro s L hs
  let z := s*(Fintype.card (Entry I)+1)
  let k := 1 + rate u
  have pos : 0 < 2*s := by positivity
  have he : 0 < Real.log 2 / (2*((2*s:ℕ):ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨q,hq,hq'⟩ := ((h ((L+2)*(1+k)*z) _ he).and (eventually_ge_atTop (2*s))).exists
  obtain ⟨W,fW,M,cnt,bit,sp⟩ := hq
  have hc := bit_limit pos hq' cnt
  have bound : s*(q/(2*s)+1) ≤ q := by
    have h' := Nat.mul_div_le q (2*s)
    nlinarith
  have budget' : s*(Fintype.card (Entry I)*q) ≤ z*q := by
    unfold z
    nlinarith [Nat.zero_le (s*q)]
  refine ⟨q,q/(2*s),Fintype.card (Entry I)*q,k*q,(L+2)*(q+k*q)*z,z,pos.trans_le hq',
    by unfold z; positivity,bound,budget',le_rfl,integral_finite M hc ?_ ?_⟩
  · intro x
    have bound (i) : |contract u (M i) x| ≤ (2:ℤ)^(rate u*q) := by
      rw [pow_mul]
      exact (ShortMasks.contract_bound u (M i) (bit i) x).trans
        (pow_le_pow_left₀ (by positivity) (mass_rate u) _)
    apply (sum_le_sum fun i _ => bound i).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold k
    rw [add_mul,one_mul,pow_add]
    have le := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self q (2*s)))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  · rwa [show (L+2)*(q+k*q)*z = (L+2)*(1+k)*z*q by ring]

variable [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem dyadic_iff_single_lift :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ SingleLift t u :=
  ⟨fun h => single_of_points (Near.dyadic_iff_points.mp h),
    fun h => dyadic_iff_nearby.mpr (nearby_of_single h)⟩

theorem single_gap_iff :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (SingleLift t u → OnSpan t u) := by
  rw [dyadic_iff_single_lift,exact_iff_span]

end
end Eto.Lift
