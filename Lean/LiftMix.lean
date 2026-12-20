import LiftMove

/-! Any exceptional slot can hold an arbitrary tensor, even one unrelated
to the orbit of the input. Regular slots must use the same catalogue. -/
namespace Eto.Lift
open PermTest Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {J K : P → Type} {C : Type} {d q r k : ℕ}
variable [Fintype P] [DecidableEq P] [∀ p,Fintype (J p)] [∀ p,Fintype (K p)]

def spike (w : Entry K) (y : Entry J) : Maps K J :=
  fun p i j => (if i = w p then 1 else 0) * (if y p = j then 1 else 0)

omit [∀ p,Fintype (K p)] in
theorem spike_apply (w x : Entry K) (y : Entry J) (v : Entry J → ℝ) :
    pull (spike w y) v x = if x = w then v y else 0 := by
  simp only [pull,spike,prod_mul_distrib,point_eq]
  by_cases e : x = w <;> simp [e]

theorem spike_sum {v : Entry J → ℝ} {y : Entry J} (hy : v y ≠ 0) (E : Entry K → ℝ)
    (x : Entry K) :
    (∑ w, E w / v y * pull (spike w y) v x) = E x := by
  simp [spike_apply,mul_ite,div_mul_cancel₀ _ hy]

variable [Fintype C]

omit [∀ p,Fintype (K p)] in
theorem selective {g : GroupAt P d → ℤ} {u : Entry J → ℤ}
    (h : Blind u q r k g) (M : C → Maps K (Block J q))
    (f : Fin d → C → ℝ) (hf : ∀ c : Fin d → C, (∏ i, f i (c i)) ≠ 0 → Sparse c r k)
    (x : Fin d → Entry K) :
    (∑ σ, (g σ : ℝ) * ∏ i, ∑ w, f i w * pull (M w) (power u q) (rep σ x i)) = 0 := by
  simp only [Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro c _
  simp only [mul_left_comm (g _ : ℝ) (∏ i, f i (c i)),← mul_sum]
  by_cases e : (∏ i, f i (c i)) = 0
  · rw [e,zero_mul]
  rw [color_vanish h M c (hf c e) x, mul_zero]

set_option maxHeartbeats 600000 in
theorem mixed_vanish {g : GroupAt P d → ℤ} {u : Entry J → ℤ}
    (nz : ∃ y, power u q y ≠ 0)
    (h : Blind u q r k g) (M : C → Maps K (Block J q)) (hc : Fintype.card C ≤ r)
    (f : Fin d → C → ℝ) (E : Fin d → Entry K → ℝ)
    (S : Finset (Fin d)) (hs : S.card ≤ k) (x : Fin d → Entry K) :
    (∑ σ, (g σ : ℝ) * ∏ i, if i ∈ S then E i (rep σ x i)
      else ∑ w, f i w * pull (M w) (power u q) (rep σ x i)) = 0 := by
  obtain ⟨y,hy⟩ := nz
  let N : C ⊕ Entry K → Maps K (Block J q) := Sum.elim M (fun w => spike w y)
  let a (i : Fin d) : C ⊕ Entry K → ℝ := Sum.elim
    (fun w => if i ∈ S then 0 else f i w)
    (fun w => if i ∈ S then E i w / power u q y else 0)
  have sp (c : Fin d → C ⊕ Entry K) (hp : (∏ i, a i (c i)) ≠ 0) : Sparse c r k := by
    refine ⟨univ.image (Sum.inl : C → C ⊕ Entry K),
      card_image_le.trans (by simpa using hc),(card_le_card ?_).trans hs⟩
    intro i hi
    by_contra ne
    simp only [mem_filter] at hi
    have out := hi.2
    cases e : c i with
    | inl w => exact out (mem_image.mpr ⟨w,mem_univ _,e.symm⟩)
    | inr w => exact hp (prod_eq_zero (mem_univ i) (by simp [e,a,ne]))
  refine Eq.trans ?_ (selective h N a sp x)
  refine sum_congr rfl fun σ _ => congrArg ((g σ : ℝ) * ·) (prod_congr rfl fun i _ => ?_)
  rw [Fintype.sum_sum_type]
  by_cases hi : i ∈ S
  · simp only [a,N,Sum.elim_inl, Sum.elim_inr, ite_eq_left hi,zero_mul,sum_const_zero,zero_add]
    exact (spike_sum hy (E i) (rep σ x i)).symm
  · simp [a,N,hi]

end
end Eto.Lift
