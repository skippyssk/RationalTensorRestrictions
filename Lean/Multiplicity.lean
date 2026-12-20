import MixedCover

/-! # Product covers with bounded overlap

At a word of coverage m in {1,...,d}, the product of (1-m/i) for 1 ≤ i ≤ d
vanishes. Its constant term is one. Every other term in the expanded product
selects at least one region, so a full test on that region is sufficient.
The intersection gates require no pivot hypothesis.
-/

open Filter
namespace Eto.MixedCover
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

variable {R A : Type} {d : ℕ}

private def atom (z : R → ℤ) : Option R → ℤ
  | none => 1
  | some r => z r

private def coeff (i : Fin d) : Option R → ℚ
  | none => 1
  | some _ => -((i.val : ℚ) + 1)⁻¹

private theorem vanish [Fintype R] (z : R → ℤ)
    (h : 0 < ∑ r, z r ∧ ∑ r, z r ≤ (d : ℤ)) :
    ∑ q : Fin d → Option R, (∏ i, coeff i (q i)) *
      ((∏ i, atom z (q i) : ℤ) : ℚ) = 0 := by
  let m := ∑ r, z r
  have hm : 0 < m ∧ m ≤ (d : ℤ) := h
  let j : Fin d := ⟨m.toNat - 1, by omega⟩
  have hj : ∑ r, z r = (j.val : ℤ) + 1 := by
    change m = (↑(m.toNat - 1) : ℤ) + 1
    omega
  have hj' : ∑ r, (z r : ℚ) = (j.val : ℚ) + 1 := by exact_mod_cast hj
  simp only [Int.cast_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin d => fun o : Option R => coeff i o * (atom z o : ℚ))]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [Fintype.sum_option]
  simp only [coeff, atom, Int.cast_one, one_mul, ← Finset.mul_sum, hj']
  have hn : (j.val : ℚ) + 1 ≠ 0 := by positivity
  rw [neg_mul, inv_mul_cancel₀ hn]
  ring

theorem bounded_union [Fintype R] [Fintype A] (z : R → A → ℤ) (v : A → ℤ)
    (cover : ∀ a, 0 < ∑ r, z r a ∧ ∑ r, z r a ≤ (d : ℤ))
    (hits : ∀ q : Fin d → Option R, q ≠ (fun _ => none) →
      ∑ a, v a * ∏ i, (q i).elim (1 : ℤ) (fun r => z r a) = 0) :
    ∑ a, v a = 0 := by
  let f (q : Fin d → Option R) (a : A) := ∏ i, atom (fun r => z r a) (q i)
  have hz : ∑ q : Fin d → Option R, (∏ i, coeff i (q i)) *
      ∑ a, (v a : ℚ) * f q a = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    simp_rw [mul_left_comm _ (v a : ℚ), ← Finset.mul_sum]
    rw [show ∑ q : Fin d → Option R, (∏ i, coeff i (q i)) * (f q a : ℚ) = 0 from
      vanish (fun r => z r a) (cover a), mul_zero]
  rw [Finset.sum_eq_single (fun _ => none)] at hz
  · simp [coeff,f,atom] at hz
    exact_mod_cast hz
  · intro q _ hq
    have h : ∑ a, v a * f q a = 0 := by
      convert hits q hq using 1
      refine Finset.sum_congr rfl fun a _ => congrArg (v a * ·) ?_
      exact Finset.prod_congr rfl fun i _ => by cases q i <;> rfl
    exact mul_eq_zero_of_right _ (by exact_mod_cast h)
  · simp

variable {P : Type} {I J : P → Type} {n : ℕ}

def intersection (g : R → Gate I n) (q : Fin d → Option R) : Gate I n :=
  fun p x => ∏ i, (q i).elim 1 (fun r => g r p x)

theorem intersection_binary {g : R → Gate I n}
    (hg : ∀ r p x, g r p x = 0 ∨ g r p x = 1) (q : Fin d → Option R) :
    ∀ p x, intersection g q p x = 0 ∨ intersection g q p x = 1 := by
  intro p x
  by_cases h : ∃ i, (q i).elim (1 : ℤ) (fun r => g r p x) = 0
  · obtain ⟨i, hi⟩ := h
    exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · right
    apply Finset.prod_eq_one
    intro i _
    have hi : (q i).elim (1 : ℤ) (fun r => g r p x) ≠ 0 := fun hn => h ⟨i,hn⟩
    cases hq : q i with
    | none => rfl
    | some r =>
      rw [hq] at hi
      exact (hg r p x).resolve_left hi

variable [Fintype P]

theorem weight_intersection (g : R → Gate I n) (q : Fin d → Option R) (a : Words I n) :
    weight (intersection g q) a = ∏ i, (q i).elim 1 (fun r => weight (g r) a) := by
  unfold weight intersection
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  cases q i <;> simp

variable {W : Type}

theorem intersection_cost (R W : Type) [Fintype R] [Fintype W] (d : ℕ) :
    Fintype.card ((Fin d → Option R) × W) =
    (Fintype.card R + 1)^d * Fintype.card W := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]

variable [DecidableEq P] [∀ p, Fintype (J p)] [∀ p, Fintype (I p)] [Fintype R] [Fintype W]
    {u : (∀ p, J p) → ℤ} {v : Words I n → ℤ} {l : ℕ}
    {M : W → SiteMatrices I J n} {g : R → Gate I n}

/-- A bounded-overlap cover suffices. The power d affects only the number
of copies, (|R|+1)^d |W|. No conditions on intersection pivots are needed. -/
theorem upgrade_bounded
    (cover : ∀ a, 0 < ∑ r, weight (g r) a ∧ ∑ r, weight (g r) a ≤ (d : ℤ))
    (hg : ∀ r p x, g r p x = 0 ∨ g r p x = 1)
    (hM : ∀ w p x y, M w p x y = 0 ∨ M w p x y = 1)
    (test : Pivot.Short (fun w => contract u (M w)) v l)
    (small : ∀ r, Small (fun w a => weight (g r) a * contract u (M w) a) l) :
    Passes u (fun z : (Fin d → Option R) × W => trim (intersection g z.1) (M z.2)) v := by
  refine ⟨fun z => trim_binary (intersection_binary hg z.1) (hM _), ?_⟩
  intro e he
  apply bounded_union (fun r => weight (g r)) (fun a => e a * v a) cover
  intro q hq
  have nonempty : ∃ i r, q i = some r := by
    by_contra h
    apply hq
    funext i
    cases hi : q i with
    | none => rfl
    | some r => exact (h ⟨i,r,hi⟩).elim
  obtain ⟨i,r,hi⟩ := nonempty
  have absorb (a : Words I n) :
      e a * weight (intersection g q) a * weight (g r) a =
        e a * weight (intersection g q) a := by
    rcases weight_binary (hg r) a with h | h
    · have hz : weight (intersection g q) a = 0 := by
        rw [weight_intersection]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi]
        exact h
      simp [hz]
    · rw [h, mul_one]
  have rule := piece test (weight (g r)) (weight_binary (hg r)) (fun w => w)
    (fun _ _ h => h) (small r)
  have killed := rule (fun a => e a * weight (intersection g q) a) (fun w => by
    simpa only [contract_trim, ← mul_assoc, absorb] using he (q,w))
  simp only [← mul_assoc, absorb] at killed
  simp only [← weight_intersection, mul_right_comm (e _) (v _)]
  exact killed

theorem full_masks_bounded {t : (∀ p, I p) → ℤ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T) (d l : ℕ)
        (g : S → Gate I n) (M : T → SiteMatrices I J n),
      (((Fintype.card S + 1)^d * Fintype.card T : ℕ) : ℝ) ≤ Real.exp (ε*n) ∧
      (∀ a, 0 < ∑ r, weight (g r) a ∧ ∑ r, weight (g r) a ≤ (d : ℤ)) ∧
      (∀ r p x, g r p x = 0 ∨ g r p x = 1) ∧
      (∀ w p x y, M w p x y = 0 ∨ M w p x y = 1) ∧
      Pivot.Short (fun w => contract u (M w)) (tpow t n) l ∧
      ∀ r, Small (fun w a => weight (g r) a * contract u (M w) a) l) :
    FullMasks t u := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨S,T,inst,inst',k,j,g',N,cnt,cover,hg,hM,test,small⟩ := hn
  refine ⟨(Fin k → Option S) × T, inferInstance,
    fun z => trim (intersection g' z.1) (N z.2), ?_, upgrade_bounded cover hg hM test small⟩
  rw [intersection_cost]
  exact cnt

end Eto.MixedCover

#print axioms Eto.MixedCover.bounded_union
#print axioms Eto.MixedCover.intersection_cost
#print axioms Eto.MixedCover.upgrade_bounded
#print axioms Eto.MixedCover.full_masks_bounded
