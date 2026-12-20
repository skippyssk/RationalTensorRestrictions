import AlphabetForce
import OrbitTest

/-! # Every short form on the chain dictionary transfers

First sum coordinate spikes over the groups. If the first failure uses
k+1 aggregate spikes, keeping all other rows fixed produces a nonzero
integer tensor with k+1 independent chain recurrences. This is impossible
below the height in the statement. The argument uses no symmetry of the
test coefficients.
-/

namespace Eto.Alphabet
open Finset Function Eto.Trains
noncomputable section

variable {G : Type} [Fintype G] {d m B k : ℕ}

private def entry (B : ℕ) (s : Finset (Fin d)) (j : Fin d → Fin m)
    (i : Fin d → Fin (m+1)) (a : Fin d) (x : G × Fin (m+1)) : ℤ :=
  if a ∈ s then (if x.2 = i a then 1 else 0) else chain m B (j a) x.2

private def test (B : ℕ) (f : (Fin d → G × Fin (m+1)) → ℤ)
    (s : Finset (Fin d)) (j : Fin d → Fin m) (i : Fin d → Fin (m+1)) : ℤ :=
  ∑ x, f x * ∏ a, entry B s j i a (x a)

private theorem test_bound {f : (Fin d → G × Fin (m+1)) → ℤ} {H : ℕ}
    (hf : ∀ x, |f x| ≤ (H : ℤ)) (s : Finset (Fin d)) (j : Fin d → Fin m)
    (i : Fin d → Fin (m+1)) :
    |test B f s j i| ≤ (H:ℤ)*((Fintype.card G:ℤ)*(m+1)*(B+1))^d := by
  have term (a : Fin d) (x : G × Fin (m+1)) : |entry B s j i a x| ≤ (B:ℤ)+1 := by
    simp only [entry,chain]
    split_ifs <;> simp [abs_of_nonneg (show (0:ℤ) ≤ 1+B by positivity)] <;> omega
  have each (x : Fin d → G × Fin (m+1)) :
      |f x * ∏ a, entry B s j i a (x a)| ≤ (H:ℤ) * (B+1)^d := by
    rw [abs_mul,Finset.abs_prod]
    apply mul_le_mul (hf x) _ (by positivity) (by positivity)
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _) (fun a _ => term a (x a))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => each x)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [mul_pow ((Fintype.card G : ℤ) * (m+1)),mul_left_comm]

private theorem recurrence (f : (Fin d → G × Fin (m+1)) → ℤ)
    (s : Finset (Fin d)) (j : Fin d → Fin m) (a : Fin d) (ha : a ∈ s)
    (i : Fin d → Fin (m+1)) (t : Fin m) :
    test B f s j (update i a t.castSucc) + B * test B f s j (update i a t.succ) =
      test B f (s.erase a) (update j a t) i := by
  simp only [test, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have changed (u : Fin (m+1)) :
      ∏ b, entry B s j (update i a u) b (x b) =
      (if (x a).2 = u then 1 else 0) * ∏ b ∈ univ.erase a, entry B s j i b (x b) := by
    rw [← mul_prod_erase _ _ (mem_univ a)]
    refine congrArg₂ (· * ·) (by simp [entry,ha]) (prod_congr rfl ?_)
    intro b hb
    simp [entry,(mem_erase.mp hb).1]
  have reduced : ∏ b, entry B (s.erase a) (update j a t) i b (x b) =
      chain m B t (x a).2 * ∏ b ∈ univ.erase a, entry B s j i b (x b) := by
    rw [← mul_prod_erase _ _ (mem_univ a)]
    refine congrArg₂ (· * ·) (by simp [entry]) (prod_congr rfl ?_)
    intro b hb
    simp [entry,(mem_erase.mp hb).1]
  rw [changed,changed,reduced,chain]
  ring

variable [DecidableEq G] [Nonempty G]

private theorem aggregate (f : (Fin d → G × Fin (m+1)) → ℤ)
    (s : Finset (Fin d)) (j : Fin d → Fin m) (i : Fin d → Fin (m+1))
    (hit : ∀ g : Fin d → G,
      ∑ x, f x * value (letter G m B)
        (fun a => if a ∈ s then .inr (g a,i a) else .inl (j a)) x = 0) :
    test B f s j i = 0 := by
  let base : G := Classical.arbitrary _
  let c (a : Fin d) (h : G) := if a ∈ s then (1 : ℤ) else if h = base then 1 else 0
  let l (a : Fin d) (h : G) : Fin m ⊕ G × Fin (m+1) :=
    if a ∈ s then .inr (h,i a) else .inl (j a)
  have eq (a : Fin d) (x : G × Fin (m+1)) :
      entry B s j i a x = ∑ h, c a h * letter G m B (l a h) x := by
    by_cases ha : a ∈ s
    · simp [entry,c,l,ha,letter,Prod.ext_iff,ite_and]
    · simp [entry,c,l,ha,letter]
  simp only [test,eq, Fintype.prod_sum,prod_mul_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro g _
  simp_rw [mul_left_comm (f _) (∏ a, c a (g a)), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (hit g)

theorem transfer {H : ℕ} (hm : 0 < m) (hb : 1 ≤ B)
    (ht : H * (Fintype.card G * (m+1) * (B+1))^d < B^(m*(k+1)))
    (f : (Fin d → G × Fin (m+1)) → ℤ) (hf : ∀ x, |f x| ≤ (H : ℤ))
    (hit : ∀ s : Finset (Fin d), s.card ≤ k →
      ∀ (j : Fin d → Fin m) (i : Fin d → Fin (m+1)) (g : Fin d → G),
      ∑ x, f x * value (letter G m B)
        (fun a => if a ∈ s then .inr (g a,i a) else .inl (j a)) x = 0) :
    ∑ x, f x = 0 := by
  have forced (s : Finset (Fin d)) (j : Fin d → Fin m) (i : Fin d → Fin (m+1)) :
      test B f s j i = 0 := by
    induction s using Finset.strongInductionOn generalizing j i with
    | _ s ih =>
      by_cases hs : s.card ≤ k
      · exact aggregate f s j i (hit s hs j i)
      apply force_zero (test B f s j) s (B := B) _ _ i
      · intro a ha y t
        have e := recurrence (B := B) f s j a ha y t
        rw [ih _ (erase_ssubset ha) (update j a t) y] at e
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left e
      · intro y
        apply lt_of_le_of_lt (test_bound hf s j y)
        have lt := ht.trans_le (Nat.pow_le_pow_right hb
          (Nat.mul_le_mul_left m (Nat.lt_of_not_ge hs)))
        exact_mod_cast lt
  let j := fun _ : Fin d => (⟨0,hm⟩ : Fin m)
  have h : ∑ i, test B f univ j i = 0 :=
    Finset.sum_eq_zero fun i _ => forced _ _ i
  simp only [test,entry,mem_univ,ite_true,Fintype.prod_ite_zero,
    Finset.prod_const_one,← funext_iff] at h
  rw [Finset.sum_comm] at h
  simpa using h

end
end Eto.Alphabet

#print axioms Eto.Alphabet.transfer
