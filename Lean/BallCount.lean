import Transport

/-! # An entropy bound for sparse edits

Count reorders of a list by putting a large integral weight on unedited cells.
The comparison is uniform in the number of slots.
-/

namespace Eto.PermTest
open Filter Trains Finset
open scoped Classical

private theorem step_estimate {b c : ℕ} (hc : c ≤ b) (n : ℕ) :
    (b+c)^n * b ≤ (b+3^n*c)*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : b*c ≤ 3^n*(b*c) := Nat.le_mul_of_pos_left _ (by positivity)
    have h₂ : 3^n*(c*c) ≤ 3^n*(b*c) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    have h : (b+c)*(b+3^n*c) ≤ (b+3^(n+1)*c)*b := by
      rw [pow_succ]
      nlinarith only [h₁,h₂]
    rw [pow_succ',mul_assoc,pow_succ' b]
    exact (Nat.mul_le_mul_left (b+c) ih).trans (by
      rw [← mul_assoc,← mul_assoc (b+3^(n+1)*c)]
      exact Nat.mul_le_mul_right _ h)

private theorem prod_orbit {U : Type} {d : ℕ} {e v : Fin d → U} (hv : v ∈ orbit e)
    (g : U → ℕ) : (∏ i, g (e i)) = ∏ i, g (v i) := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hv
  exact (Equiv.prod_comp σ (fun i => g (e i))).symm

private theorem weighted_orbit {X : Type} [Fintype X] {q d b : ℕ}
    (e : Fin d → Fin q → Option X) :
    (orbit e).card * b^(q*d) ≤
      (b+Fintype.card X)^(q*d) * b^(∑ i, (univ.filter (fun a => e i a ≠ none)).card) := by
  let f : Option X → ℕ := fun z => if z = none then b else 1
  let g : (Fin q → Option X) → ℕ := fun u => ∏ a, f (u a)
  let h : (Fin d → Fin q → Option X) → ℕ := fun v => ∏ i, g (v i)
  have part (u : Fin q → Option X) :
      g u * b^(univ.filter (fun a => u a ≠ none)).card = b^q := by
    have hf := card_filter_add_card_filter_not (s := univ) (fun a => u a = none)
    simp only [g,f,prod_ite,prod_const,one_pow,mul_one,← pow_add]
    simpa only [Ne,card_univ,Fintype.card_fin] using congrArg (fun n => b^n) hf
  have pair :
      h e * b^(∑ i, (univ.filter (fun a => e i a ≠ none)).card) = b^(q*d) := by
    unfold h
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    simp only [part,prod_const,card_univ,Fintype.card_fin,pow_mul]
  have total : ∑ v, h v = (b+Fintype.card X)^(q*d) := by
    have a : ∑ z, f z = b+Fintype.card X := by
      rw [Fintype.sum_option]
      simp [f]
    have c : ∑ u, g u = (b+Fintype.card X)^q := by
      unfold g
      rw [← Fintype.prod_sum (fun (_ : Fin q) z => f z)]
      simp only [a, prod_const, card_univ, Fintype.card_fin]
    unfold h
    rw [← Fintype.prod_sum (fun (_ : Fin d) u => g u)]
    simp only [c, prod_const, card_univ, Fintype.card_fin,pow_mul]
  have sub : (orbit e).card * h e ≤ (b+Fintype.card X)^(q*d) := by
    rw [← total, ← Nat.nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset (f := h) (subset_univ (orbit e)))
    apply le_of_eq
    refine sum_congr rfl ?_
    intro v hv
    exact prod_orbit hv g
  rw [← pair,← mul_assoc]
  exact Nat.mul_le_mul_right _ sub

private theorem edit_exponent {b c L E n m A : ℕ} (hb : 0 < b)
    (cost : (b+c)^L ≤ 2*b^L)
    (cap : b*L*E ≤ n) (h : A*b^n ≤ (b+c)^n*b^E) (hm : 2*n ≤ m*L)
    (hl : 0 < L) : A ≤ 2^m := by
  have extra : (b^E)^L ≤ 2^n := by
    calc
      _ ≤ ((2^b)^E)^L := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le E) L
      _ = 2^(b*L*E) := by rw [← pow_mul,← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) cap
  apply (Nat.pow_le_pow_iff_left hl.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (b^L)^n by positivity)
  calc
    _ = (A*b^n)^L := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm L n]
    _ ≤ ((b+c)^n*b^E)^L := Nat.pow_le_pow_left h _
    _ = ((b+c)^L)^n * (b^E)^L := by rw [mul_pow,← pow_mul,← pow_mul (b+c),Nat.mul_comm L n]
    _ ≤ (2*b^L)^n * 2^n := Nat.mul_le_mul (Nat.pow_le_pow_left cost _) extra
    _ = 2^(2*n) * (b^L)^n := by rw [mul_pow,two_mul,pow_add]; ring
    _ ≤ _ := by rw [← pow_mul 2]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)

/-- A small fraction of individual edits gives few distinct lists outside
a small fraction of entire slots. This bound holds for arbitrary degree. -/
theorem sparse_edits (X : Type) [Fintype X] (r : ℕ) (hr : 0 < r) :
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ d : ℕ,
      ∀ e : Fin d → Fin q → Option X,
      (∑ i, (Finset.univ.filter (fun a => e i a ≠ none)).card) ≤ q*d/s →
        Sparse e (2^(q/r)) (d/r) := by
  let R := r*r
  let L := 4*R
  let c := Fintype.card X
  let b := 3^L*c+1
  have hR : 0 < R := by unfold R; positivity
  have hL : 0 < L := by unfold L; positivity
  have hb : 0 < b := Nat.succ_pos _
  have hc : c ≤ b := Nat.le_succ_of_le (Nat.le_mul_of_pos_left c (by positivity))
  have cost : (b+c)^L ≤ 2*b^L := by
    apply Nat.le_of_mul_le_mul_right _ hb
    refine (step_estimate hc L).trans ?_
    rw [mul_right_comm 2]
    have h : b+3^L*c ≤ 2*b := by unfold b; omega
    exact Nat.mul_le_mul_right _ h
  refine ⟨b*L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with q hq
  intro d e he
  apply few_of_small
  refine lt_of_le_of_lt ?_ (few_budget (q := q) (d := d) hr)
  apply edit_exponent hb cost ((Nat.mul_le_mul_left _ he).trans
    (Nat.mul_div_le _ _)) (weighted_orbit e) _ hL
  have h : q ≤ R*(2*(q/R)) := by
    have hl : 0 < q/R := Nat.div_pos hq hR
    exact (Nat.lt_mul_div_succ q hR).le.trans (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ 2*(R*(2*(q/R))*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d h)
    _ = _ := by change _ = q/R*d*L; unfold L; ring

end Eto.PermTest

#print axioms Eto.PermTest.sparse_edits
