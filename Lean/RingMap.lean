import RingBase

/-! # Exact cycle distillation from a family of common-color codes

Each local matrix selects its two prescribed port words. A fixed demand
word selects just one possible color and at most one tuple of port words.
The cycle tensor tests whether the resulting adjacent edge words agree.
-/
namespace Eto.RingNet
open Filter
open scoped Classical

theorem distill {m : ℕ} {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ c : ℕ, (c:ℝ) ≤ Real.exp (ε*n) ∧ Code m (Fin n → D) (Fin n → E) c) :
    ExactRestriction (I := fun _ : Fin (m+1) => D) (J := fun _ => E × E)
      (diag m D) (wire m E) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨c,hc,col,lab,rigid⟩ := hn
  let next := finRotate (m+1)
  let ports (p : Fin (m+1)) (d : Fin n → D) (i : Fin n) := (lab d p i,lab d (next p) i)
  let gate (j : Fin c) (p : Fin (m+1)) (d : Fin n → D) (e : Fin n → E × E) : ℚ :=
    if col d = j ∧ e = ports p d then 1 else 0
  refine ⟨Fin c,inferInstance,gate,by simpa using hc,?_⟩
  intro a
  let x (p : Fin (m+1)) (i : Fin n) := a i p
  let b (i : Fin n) (p : Fin (m+1)) := ports p (x p) i
  have select (j : Fin c) (s : Fin n → Fin (m+1) → E × E) :
      (∏ p, gate j p (x p) (fun i => s i p)) =
        if (∀ p, col (x p) = j) ∧ b = s then (1:ℚ) else 0 := by
    have eq : (∀ p, (fun i => s i p) = ports p (x p)) ↔ b = s := by
      constructor
      · intro hs
        funext i p
        exact (congrFun (hs p) i).symm
      · rintro rfl p
        rfl
    simp only [gate,Fintype.prod_ite_zero,Finset.prod_const_one,forall_and,eq]
  have demand : (∏ i, diag m D (a i)) =
      if ∀ p, x p = x 0 then (1:ℚ) else 0 := by
    simp only [diag,Fintype.prod_ite_zero,Finset.prod_const_one,x,funext_iff]
    exact ite_congr (propext forall_comm) (fun _ => rfl) (fun _ => rfl)
  have supply : (∏ i, wire m E (b i)) =
      if ∀ p, lab (x p) (next p) = lab (x (next p)) (next p) then (1:ℚ) else 0 := by
    simp only [wire,Fintype.prod_ite_zero,Finset.prod_const_one,b,ports,next,funext_iff]
    exact ite_congr (propext forall_comm) (fun _ => rfl) (fun _ => rfl)
  rw [demand, Finset.sum_eq_single (col (x 0))]
  · rw [Finset.sum_eq_single b]
    · rw [select, supply]
      by_cases hx : ∀ p, x p = x 0
      · simp [hx]
      rw [ite_eq_right hx]
      by_cases hk : ∀ p, col (x p) = col (x 0)
      · have bad : ¬ ∀ p, lab (x p) (next p) = lab (x (next p)) (next p) :=
          fun he => hx (rigid x hk he)
        rw [ite_eq_right bad, mul_zero]
      simp [hk]
    · intro s _ hs
      rw [select, ite_eq_right (fun hb => hs hb.2.symm),zero_mul]
    · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro s _
    rw [select,ite_eq_right (fun hb => hj (hb.1 0).symm),zero_mul]
  · simp

end Eto.RingNet

#print axioms Eto.RingNet.distill
