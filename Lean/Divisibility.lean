import LiftTest

/-! Divisibility replaces an Archimedean error estimate. The integer
multiple in the error term can have any height. -/
namespace Eto.Lift
open Finset
noncomputable section
variable {G : Type} {d k m b c l : ℕ} {M : ℤ}

def Residue (k : ℕ) (M : ℤ) (v : ℤ) (y : ℝ) : Prop :=
  |v| ≤ 2^k ∧ ∃ z : ℤ, (v:ℝ) - y = (M:ℝ)*z

def intMix (M : ℤ) (v z : Fin d → ℤ) (S : Finset (Fin d)) : ℤ :=
  ∏ i, if i ∈ S then M*z i else v i - M*z i

theorem mix_cast (v z : Fin d → ℤ) (y : Fin d → ℝ)
    (rel : ∀ i, (v i:ℝ) - y i = (M:ℝ)*z i) (S : Finset (Fin d)) :
    (intMix M v z S : ℝ) =
      ∏ i, if i ∈ S then (v i:ℝ) - y i else y i := by
  rw [intMix,Int.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  split <;> push_cast <;> linarith [rel i]

theorem int_expand (M : ℤ) (v z : Fin d → ℤ) :
    ∏ i, v i = ∑ S ∈ (univ : Finset (Fin d)).powerset, intMix M v z S := by
  have eq := prod_add (fun i => M*z i) (fun i => v i - M*z i) univ
  simp only [add_sub_cancel] at eq
  rw [eq]
  refine sum_congr rfl fun S _ => ?_
  unfold intMix
  rw [prod_ite]
  congr 2 <;> ext i <;> simp

theorem mix_dvd (M : ℤ) (v z : Fin d → ℤ) (S : Finset (Fin d)) (hs : m < S.card) :
    M^(m+1) ∣ intMix M v z S := by
  unfold intMix
  rw [prod_ite,prod_mul_distrib,prod_const]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  simpa using hs

theorem small_multiple {n D : ℤ} (h : D ∣ n) (e : |n| < D) : n = 0 := by
  by_contra hn
  apply (not_lt.mpr (Int.le_of_dvd (abs_pos.mpr hn) ?_)) e
  rcases abs_choice n with a | a <;> simpa [a] using h

theorem residue_zero {v : ℤ} (h : Residue k M v 0) (le : (2:ℤ)^k < M) : v = 0 := by
  obtain ⟨hv,z,eq⟩ := h
  rw [sub_zero] at eq
  exact small_multiple ⟨z,by exact_mod_cast eq⟩ (hv.trans_lt le)

theorem weighted_dvd [Fintype G] (g : G → ℤ) (v : G → Fin d → ℤ) (y : G → Fin d → ℝ)
    (h : ∀ s i, Residue k M (v s i) (y s i))
    (kill : ∀ S : Finset (Fin d), S.card ≤ m → (∑ s, (g s : ℝ)*mix v y S s) = 0) :
    M^(m+1) ∣ (∑ s, g s * ∏ i, v s i) := by
  choose z hz using fun s i => (h s i).2
  have van (S : Finset (Fin d)) (hs : S.card ≤ m) :
      (∑ s, g s * intMix M (v s) (z s) S) = 0 := by
    have e : ((∑ s, g s * intMix M (v s) (z s) S : ℤ) : ℝ) = 0 := by
      simp only [Int.cast_sum,Int.cast_mul,mix_cast _ _ _ (hz _)]
      exact kill S hs
    exact_mod_cast e
  have eq (s) := int_expand M (v s) (z s)
  simp only [eq,mul_sum]
  rw [sum_comm]
  refine dvd_sum fun S _ => ?_
  by_cases hs : S.card ≤ m
  · rw [van S hs]
    exact dvd_zero _
  exact dvd_sum fun s _ => dvd_mul_of_dvd_right (mix_dvd _ _ _ _ (lt_of_not_ge hs)) _

theorem residue_truncate [Fintype G] (g : G → ℤ) (v : G → Fin d → ℤ) (y : G → Fin d → ℝ)
    (h : ∀ s i, Residue k M (v s i) (y s i))
    (hb : Fintype.card G ≤ 2^b) (hc : ∀ s, |g s| ≤ 2^c)
    (size : 2^l ≤ M) (gap : d + b + c + (k+1)*d < l*(m+1))
    (kill : ∀ S : Finset (Fin d), S.card ≤ m → (∑ s, (g s : ℝ)*mix v y S s) = 0) :
    (∑ s, g s * ∏ i, v s i) = 0 := by
  apply small_multiple (weighted_dvd g v y h kill)
  apply (abs_sum_le_sum_abs _ _).trans_lt
  have bound (s : G) : |g s * ∏ i, v s i| ≤ 2^c * 2^(k*d) := by
    rw [abs_mul,abs_prod]
    apply mul_le_mul (hc s) _ (by positivity) (by positivity)
    apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (h s i).1)).trans
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
  apply (sum_le_sum (fun s _ => bound s)).trans_lt
  rw [sum_const,nsmul_eq_mul,card_univ]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hb : (Fintype.card G:ℤ) ≤ 2^b)
    (by positivity : 0 ≤ (2:ℤ)^c * 2^(k*d))).trans_lt
  rw [← pow_add,← pow_add]
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) size _)
  rw [← pow_mul]
  apply pow_lt_pow_right₀ (by norm_num)
  rw [add_mul,one_mul] at gap
  omega

end
end Eto.Lift
