import Chunks

/-! Encode a truncated expansion by choosing the exceptional positions and
charging the larger alphabet only at those positions. -/
namespace Eto.Lift
open Finset
open scoped Classical
noncomputable section
variable {m h a e : ℕ} {C E : Type} [Fintype C] [Fintype E]

def smallSets (m h : ℕ) : Finset (Finset (Fin m)) :=
  (univ : Finset (Fin m)).powerset.filter (fun S => S.card ≤ h)

def lettersAt (C E : Type) [Fintype C] [Fintype E] (S : Finset (Fin m)) (i : Fin m) :
    Finset (C ⊕ E) :=
  if i ∈ S then univ.image Sum.inr else univ.image Sum.inl

abbrev Code (C E : Type) [Fintype C] [Fintype E] (m h : ℕ) :=
  (S : ↥(smallSets m h)) × ↥(Fintype.piFinset (lettersAt C E S.val))

def word (w : Code C E m h) : Fin m → C ⊕ E := w.2.val

theorem code_card (hc : Fintype.card C ≤ 2^a) (he : Fintype.card E ≤ 2^e) (m h : ℕ) :
    Fintype.card (Code C E m h) ≤ 2^(m+a*m+e*h) := by
  have sz (S : Finset (Fin m)) (hs : S ∈ smallSets m h) :
      (Fintype.piFinset (lettersAt C E S)).card ≤ 2^(a*m+e*h) := by
    have sh : S.card ≤ h := (mem_filter.mp hs).2
    rw [Fintype.card_piFinset]
    have lt (i : Fin m) :
        (lettersAt C E S i).card ≤ if i ∈ S then 2^e else 2^a := by
      unfold lettersAt
      split
      · exact card_image_le.trans (by simpa using he)
      · exact card_image_le.trans (by simpa using hc)
    apply (Finset.prod_le_prod (fun i _ => lt i)).trans
    rw [prod_ite (fun _ => 2^e) (fun _ => 2^a),prod_const,prod_const,
      ← pow_mul,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_comm]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by simp)))
    apply Nat.mul_le_mul_left
    simpa using sh
  unfold Code
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [sum_coe_sort (smallSets m h) (fun S => (Fintype.piFinset (lettersAt C E S)).card)]
  apply (sum_le_sum sz).trans
  rw [sum_const,smul_eq_mul,add_assoc,pow_add _ m]
  have small : (smallSets m h).card ≤ 2^m := by
    unfold smallSets
    exact (card_filter_le _ _).trans (by simp)
  exact Nat.mul_le_mul_right _ small

theorem code_sum (f : Fin m → C ⊕ E → ℝ) (h : ℕ) :
    (∑ w : Code C E m h, ∏ i, f i (word w i)) =
      ∑ S ∈ smallSets m h, ∏ i, if i ∈ S then ∑ z : E, f i (.inr z)
                                  else ∑ c : C, f i (.inl c) := by
  rw [Fintype.sum_sigma]
  simp only [word]
  rw [sum_coe_sort (smallSets m h) (fun S => ∑ w : ↥(Fintype.piFinset (lettersAt C E S)), ∏ i, f i (w.val i))]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_coe_sort (Fintype.piFinset (lettersAt C E S)) (fun w => ∏ i, f i (w i)),← prod_univ_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold lettersAt
  split
  · exact sum_image (fun _ _ _ _ h => Sum.inr.inj h)
  · exact sum_image (fun _ _ _ _ h => Sum.inl.inj h)

theorem truncated_error (v : Fin m → ℤ) (y : Fin m → ℝ) {k l l' : ℕ}
    (hv : ∀ i, |v i| ≤ 2^k) (he : ∀ i, |(v i : ℝ) - y i| ≤ ((2:ℝ)^l)⁻¹)
    (gap : m + (k+1)*m + l' < l*(h+1)) :
    |(∏ i, (v i : ℝ)) -
      ∑ S ∈ smallSets m h, ∏ i, if i ∈ S then (v i : ℝ) - y i else y i| < ((2:ℝ)^l')⁻¹ := by
  let B := (univ : Finset (Fin m)).powerset
  let G := B.filter (fun S => ¬ S.card ≤ h)
  have eq : (∏ i, (v i : ℝ)) =
      (∑ S ∈ smallSets m h, mix (fun _ : Unit => v) (fun _ => y) S ()) +
      (∑ S ∈ G, mix (fun _ : Unit => v) (fun _ => y) S ()) := by
    rw [expand (fun _ : Unit => v) (fun _ => y) ()]
    exact (sum_filter_add_sum_filter_not B _ _).symm
  rw [eq]
  erw [add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans_lt
  have sz (S) (hs : S ∈ G) :=
    large_bound (fun _ : Unit => v) (fun _ => y) (fun _ => hv) (fun _ => he) () S
      (lt_of_not_ge (mem_filter.mp hs).2)
  apply (sum_le_sum sz).trans_lt
  rw [sum_const,nsmul_eq_mul]
  have le : (G.card:ℝ) ≤ 2^m := by
    have : G.card ≤ 2^m := (card_filter_le _ _).trans (by simp [B])
    exact_mod_cast this
  apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (2:ℝ)^((k+1)*m) / 2^(l*(h+1)))).trans_lt
  rw [← mul_div_assoc,← pow_add,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) gap

end
end Eto.Lift
