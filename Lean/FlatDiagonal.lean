import FlatFactor
import PairRational

/-! Exact comparison of diagonal powers bounds the dimensions. -/

namespace Eto.Incidence
noncomputable section
open Filter Topology

def diagArray (d : ℕ) (a : Bool → Fin d) : ℚ :=
  (PairTarget (I := fun _ : Bool => Fin d) true false id id a : ℚ)

theorem diagArray_apply (d : ℕ) (a : Bool → Fin d) :
    diagArray d a = if a true = a false then 1 else 0 := by
  simp [diagArray,PairTarget]

private theorem diag_power {n d : ℕ} (a : Fin n → Bool → Fin d) :
    (∏ i, diagArray d (a i)) =
      if (fun i => a i true) = (fun i => a i false) then 1 else 0 := by
  simp only [diagArray_apply, Fintype.prod_ite_zero, Finset.prod_const_one, funext_iff]

private theorem exact_count {n d e : ℕ} {W : Type} [Fintype W]
    (M : W → Bool → (Fin n → Fin d) → (Fin n → Fin e) → ℚ)
    (h : ∀ a : Fin n → Bool → Fin d, (∏ i, diagArray d (a i)) =
       ∑ j, ∑ s : Fin n → Bool → Fin e,
         (∏ b, M j b (fun i => a i b) (fun i => s i b)) * ∏ i, diagArray e (s i)) :
    d^n ≤ Fintype.card W * e^n := by
  let A : Matrix (Fin n → Fin d) (W × (Fin n → Fin e)) ℚ :=
    Matrix.of fun a js => M js.1 true a js.2
  let B : Matrix (W × (Fin n → Fin e)) (Fin n → Fin d) ℚ :=
    Matrix.of fun js b => M js.1 false b js.2
  have eq : A * B = 1 := by
    ext a b
    let x (i : Fin n) (p : Bool) := if p then a i else b i
    have hx : (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℚ) a b =
        ∏ i, diagArray d (x i) := by
      rw [Matrix.one_apply, diag_power]
      simp [x]
    rw [hx, h, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    let dup (s : Fin n → Fin e) (_i : Fin n) (_b : Bool) := s _i
    have inj : Function.Injective dup := fun s t he =>
      funext fun i => congrFun (congrFun he i) true
    refine Fintype.sum_of_injective dup inj _ _ ?_ ?_
    · intro s hs
      have ne : (fun i => s i true) ≠ (fun i => s i false) := by
        intro yes
        apply hs
        refine ⟨fun i => s i true,?_⟩
        funext i b
        cases b
        · exact congrFun yes i
        · rfl
      rw [diag_power, ite_eq_right ne, mul_zero]
    · intro s
      rw [diag_power, ite_eq_left rfl, mul_one, Fintype.prod_bool]
      rfl
  have le := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [eq, Matrix.rank_one] at le
  simpa using le

theorem diagonal_le {d e : ℕ}
    (h : Dyadic (I := fun _ : Bool => Fin d) (J := fun _ : Bool => Fin e)
      (diagArray d) (diagArray e)) : d ≤ e := by
  by_contra! he
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) he
  have ev := pair_exact (I := fun _ : Bool => Fin d) (J := fun _ : Bool => Fin e)
    true false (by decide) id id Function.surjective_id Function.surjective_id
    (fun _ => ⟨0,hd⟩) (diagArray e) h
  have close : Tendsto (fun z : ℝ => Real.exp z * (e : ℝ)) (𝓝[>] 0) (𝓝 (e : ℝ)) := by
    have hf : Continuous (fun z : ℝ => Real.exp z * (e : ℝ)) := by fun_prop
    simpa using hf.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ)) |>.tendsto
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hlt⟩ := (pos.and
    (close.eventually_lt tendsto_const_nhds (show (e:ℝ) < (d:ℝ) by exact_mod_cast he))).exists
  obtain ⟨n,⟨W,fw,M,cnt,eq⟩,hn⟩ := ((ev ε hε).and (eventually_gt_atTop 0)).exists
  have le : (d:ℝ)^n ≤ (Fintype.card W : ℝ) * (e:ℝ)^n := by
    exact_mod_cast exact_count M eq
  refine (not_lt_of_ge le) ?_
  calc
    _ ≤ Real.exp (ε * n) * (e:ℝ)^n := mul_le_mul_of_nonneg_right cnt (by positivity)
    _ = (Real.exp ε * e)^n := by rw [mul_comm ε, Real.exp_nat_mul, mul_pow]
    _ < _ := pow_lt_pow_left₀ hlt (by positivity) hn.ne'

end
end Eto.Incidence

#print axioms Eto.Incidence.diagArray_apply
#print axioms Eto.Incidence.diagonal_le
