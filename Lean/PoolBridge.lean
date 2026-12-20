import Pool

/-! A pool for each block directly yields the congruence criterion.
When the pool has bounded size the same data give exact span membership
for every vector actually used at a suitably chosen modulus. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {C D : Type} {q r k N s : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

omit [∀ p,Fintype (I p)] in
theorem mass_pool [Fintype C] (M : C → SiteMatrices I J q) (u : Entry J → ℤ)
    (hc : Fintype.card C ≤ 2^(q/r)) (bit : ∀ w p i j, M w p i j = 0 ∨ M w p i j = 1)
    (x : Words I q) :
    ∑ i, |contract u (M i) x| ≤ 2^((1+rate u)*q) := by
  have bound (i) : |contract u (M i) x| ≤ (2:ℤ)^(rate u*q) := by
    rw [pow_mul]
    exact (ShortMasks.contract_bound u (M i) (bit i) x).trans
      (pow_le_pow_left₀ (by positivity) (mass_rate u) _)
  apply (sum_le_sum fun i _ => bound i).trans
  rw [sum_const,card_univ,nsmul_eq_mul,add_mul,one_mul,pow_add]
  have le := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self q r))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

theorem read_mod [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (V : D → Words I q → ℤ) (cap : ∀ j x, |V j x| ≤ 2^k)
    (h : ReadAt t (fun i => contract u (M i)) V N) :
    Via t u q r (Residue k N) := by
  obtain ⟨G,fG,j,b,H,valid,dec⟩ := h
  choose d hd using fun i => (valid i).2
  refine ⟨Block I q,inferInstance,C,G,inferInstance,fG,fun i => fromInt (M i),
    fun i x => V (j i) ((pack I q).symm x),fun i w => d i w,b,H,hc,?_,dec⟩
  intro i x
  simp only [fromInt_apply]
  exact inner_residue (v := V (j i)) (A := fun w => contract u (M w))
    (d := d i) (cap _ _) (hd _ _)

theorem congruent_of_pools (h : Pools t u) : Congruent t u := by
  intro r L hr
  let k := 1 + rate u
  filter_upwards [h r (L*(1+k)) hr] with q hq
  obtain ⟨C,D,fC,fD,M,V,hc,_,bit,cap,all⟩ := hq
  let N := 2^(L*(1+k)*q)
  refine ⟨k*q,(N:ℤ),?_,read_mod M hc V (fun j x =>
    (cap j x).trans (mass_pool M u hc bit x)) (all N (by unfold N; positivity) le_rfl)⟩
  unfold N
  rw [show L*(q+k*q) = L*(1+k)*q by ring]
  exact_mod_cast le_refl _

theorem hull_sum {X : Type} [Fintype C] {A : C → X → ℤ} {v : X → ℤ}
    (h : rat v ∈ hull A) :
    ∃ b : C → ℝ, ∀ x, (v x:ℝ) = ∑ i, b i * (A i x:ℝ) := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  refine ⟨fun i => (b i:ℝ),fun x => ?_⟩
  have e := congrFun hb x
  simp [Finset.sum_apply,rat] at e
  have f := congrArg (fun a : ℚ => (a:ℝ)) e.symm
  push_cast at f
  exact f

theorem read_exact [Fintype C] (M : C → SiteMatrices I J q) (hc : Fintype.card C ≤ r)
    (V : D → Words I q → ℤ) (h : ReadAt t (fun i => contract u (M i)) V N)
    (good : ∀ j, SmallMod (fun i => contract u (M i)) (V j) N →
      rat (V j) ∈ hull (fun i => contract u (M i))) :
    Via t u q r Exact := by
  obtain ⟨G,fG,j,b,H,valid,dec⟩ := h
  choose d hd using fun i => hull_sum (good (j i) (valid i))
  refine ⟨Block I q,inferInstance,C,G,inferInstance,fG,fun i => fromInt (M i),
    fun i x => V (j i) ((pack I q).symm x),d,b,H,hc,?_,dec⟩
  intro i x
  simp only [fromInt_apply,Exact]
  exact hd i _

theorem release_pool (big : 4 + Fintype.card (Entry I) + (1+rate u) + (1+rate u) ≤ q)
    (h : Pool t u q (2^(q/r)) (2^((s+5)*q)) (fun n => n ≤ 2^(s*q))) :
    Via t u q (2^(q/r)) Exact := by
  obtain ⟨C,D,fC,fD,M,V,hc,sz,bit,cap,all⟩ := h
  have ac : Fintype.card C + 1 ≤ 2^(q+1) := by
    have lt := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self q r))
    rw [pow_succ]
    have : 0 < (2:ℕ)^q := by positivity
    omega
  have dc : Fintype.card (Words I q) ≤ 2^(Fintype.card (Entry I)*q) := by
    rw [Fintype.card_congr (pack I q)]
    exact pad_size I q
  have ht := mass_pool M u hc bit
  obtain ⟨R,pos,le,good⟩ := good_modulus (fun i => contract u (M i)) V ac dc
    (fun i x => ((column_mod (fun w => contract u (M w)) i 1).1 x).trans (ht x))
    (fun j x => (cap j x).trans (ht x)) (pool_budget big sz)
  exact read_exact M hc V (all R pos le) good

theorem span_of_pools (h : BoundedPools t u) : OnSpan t u := by
  intro r hr
  obtain ⟨s,step⟩ := h r hr
  filter_upwards [eventually_ge_atTop (4 + Fintype.card (Entry I) + (1+rate u) + (1+rate u)),
    step (s+5)] with q big pool
  exact release_pool big pool

end
end Eto.Lift
