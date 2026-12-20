import PoolBridge

/-! # The precise price of reusing integral lifts across moduli -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {C D : Type} {q r k N s : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def costFactor (I : P → Type) [∀ p,Fintype (I p)] (u : Entry J → ℤ) (q r : ℕ) : ℕ :=
  ((q/r+1)+(Fintype.card (Entry I)*q+((1+rate u)*q+(1+rate u)*q)))*2^(q/r+1)

theorem large_pool {d : ℕ} {g : GroupAt P d → ℤ}
    (bad : Witness t u q (2^(q/r)) (d/r) g) (h : Pool t u q (2^(q/r)) N (fun n => n ≤ k)) :
    2^N ≤ (N+1) * 2^(costFactor I u q r*k) := by
  obtain ⟨C,D,fC,fD,M,V,hc,sz,bit,cap,all⟩ := h
  by_contra! short
  have ac : Fintype.card C + 1 ≤ 2^(q/r+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^(q/r) := by positivity
    omega
  have dc : Fintype.card (Words I q) ≤ 2^(Fintype.card (Entry I)*q) := by
    rw [Fintype.card_congr (pack I q)]
    exact pad_size I q
  have ht := mass_pool M u hc bit
  have bound : (N+1)*2^(costFactor I u q r*Fintype.card D) < 2^N :=
    lt_of_le_of_lt (by gcongr) short
  obtain ⟨R,pos,le,good⟩ := good_modulus (fun i => contract u (M i)) V ac dc
    (fun i x => ((column_mod (fun w => contract u (M w)) i 1).1 x).trans (ht x))
    (fun j x => (cap j x).trans (ht x)) bound
  obtain ⟨blind,x,hx⟩ := bad
  exact hx (test_power t (exact_test (read_exact M hc V (all R pos le) good) blind) x)

theorem pool_from_span [Fintype C] (M : C → SiteMatrices I J q)
    (hc : Fintype.card C ≤ 2^(q/r)) (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (eq : ∃ b : C → ℚ, ∀ x, ((tpow t q x : ℤ):ℚ) = ∑ i, b i*(contract u (M i) x:ℚ)) :
    Pool t u q (2^(q/r)) N (fun n => n ≤ 2^(1*q)) := by
  obtain ⟨b,hb⟩ := eq
  let A := fun i => contract u (M i)
  refine ⟨C,C,inferInstance,inferInstance,M,A,hc,?_,bit,
    fun i => (column_mod A i 0).1,?_⟩
  · rw [one_mul]
    exact hc.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  intro R _ _
  refine ⟨C,inferInstance,id,fun i => (b i:ℝ),idMap _,fun i => column_mod A i _,?_⟩
  funext x
  rw [pull_id]
  have e := congrArg (fun z : ℚ => (z:ℝ)) (hb ((pack I q).symm x))
  push_cast at e
  simpa [power,A] using e

variable [Nonempty P] [∀ p,Nonempty (I p)] [∀ p,Nonempty (J p)]

theorem bounded_pools_of_exact
    (h : ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) : BoundedPools t u := by
  intro r hr
  refine ⟨1,fun L => ?_⟩
  have he : 0 < Real.log 2 / (2*(r:ℝ)) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  filter_upwards [fullMasks_of_exact h _ he,eventually_ge_atTop r] with q hq le
  obtain ⟨C,fC,M,cnt,bit,test⟩ := hq
  exact pool_from_span M (bit_limit hr le cnt) bit ((integral_span_iff _ _).mp test)

theorem dyadic_iff_pools :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Pools t u :=
  ⟨fun h => pools_of_uniform (dyadic_iff_uniform.mp h),
   fun h => dyadic_iff_congruent.mpr (congruent_of_pools h)⟩

theorem exact_iff_bounded_pools :
    ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ BoundedPools t u :=
  ⟨bounded_pools_of_exact,fun h => exact_iff_span.mpr (span_of_pools h)⟩

theorem pool_gap :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
      ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Pools t u → BoundedPools t u) := by
  rw [dyadic_iff_pools,exact_iff_bounded_pools]

theorem pool_divergence (h : Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)))
    (fail : ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) :
    ∃ r : ℕ, 0 < r ∧ ∀ L : ℕ, ∀ᶠ q : ℕ in atTop,
      Pool t u q (2^(q/r)) (2^(L*q)) (fun _ => True) ∧
      ∀ N k : ℕ, Pool t u q (2^(q/r)) N (fun n => n ≤ k) →
        2^N ≤ (N+1)*2^(costFactor I u q r*k) := by
  obtain ⟨r,hr,bad⟩ := PermTest.height_diverges h fail
  refine ⟨r,hr,fun L => ?_⟩
  filter_upwards [dyadic_iff_pools.mp h r L hr,bad 0] with q good hp
  obtain ⟨g,hg⟩ := hp.1
  exact ⟨good,fun _ _ => large_pool hg⟩

end
end Eto.Lift
