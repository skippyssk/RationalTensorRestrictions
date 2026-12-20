import TriEntropy
import TriSlice
import Match

/-! # A simultaneous linear entropy gap even without any copied coordinate -/
namespace Eto.Triangle
open Eto.Joint
open scoped Classical
noncomputable section

theorem both {D : Type} [Fintype D] [Nonempty D]
    (A B C : Matrix (D × D) (D × D) ℚ)
    (hA : A.rank = Fintype.card (D × D)) (hB : B.rank = Fintype.card (D × D))
    (hC : C.rank = Fintype.card (D × D)) :
    ∃ h, Law h (live (change A B C)) ∧
      H h ab = Real.log (Fintype.card ((D × D) × D) : ℝ) ∧
      H h bc = Real.log (Fintype.card ((D × D) × D) : ℝ) :=
  two_pairs (D := D) _ (fun b => matching _ (slice_rank A B C hA hB hC b))

abbrev Bit (n : ℕ) := Fin n → Fin 2
abbrev Side (n : ℕ) := Bit n × Bit n

def Same {T : Type} (x : Triple T) : Prop := x.1 = x.2.1 ∧ x.2.1 = x.2.2

def gap := Real.log 8 - Real.log 7

theorem gap_pos : 0 < gap := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))

theorem card_count (n : ℕ) :
    Real.log (Fintype.card (Side n × Bit n) : ℝ) = n * Real.log 8 := by
  simp only [Side,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,← mul_pow]
  norm_num [Real.log_pow]

variable {n : ℕ} (A B C : Matrix (Side n) (Side n) ℚ)
    (hA : A.rank = Fintype.card (Side n)) (hB : B.rank = Fintype.card (Side n))
    (hC : C.rank = Fintype.card (Side n))

include hA hB hC in
theorem pair_entropy :
    ∃ h, Law h (live (change A B C)) ∧
      H h ab = n * Real.log 8 ∧ H h bc = n * Real.log 8 := by
  rw [← card_count]
  exact both A B C hA hB hC

theorem tag_cap {T : Type} [Fintype T] (q : Triple (Fin 7) → ℝ)
    (hq : Law q Same) (f : Triple (Fin 7) → T) : H q f ≤ Real.log 7 := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using diagonal_cap q hq f

include hA hB hC in
/-- Both inequalities fail for the very same output law. The label law
on the seven-term source is allowed to depend on the output law. -/
theorem overlap_gap (hn : 0 < n) {ε : ℝ} (small : ε < gap) :
    ∃ h, Law h (live (change A B C)) ∧
      ∀ q : Triple (Fin 7) → ℝ, Law q Same →
        n * H q ab + n * ε < H h ab ∧
        n * H q bc + n * ε < H h bc := by
  obtain ⟨h,hh,e₁,e₂⟩ := pair_entropy A B C hA hB hC
  refine ⟨h,hh,fun q hq => ?_⟩
  rw [e₁,e₂,← mul_add,← mul_add]
  unfold gap at small
  have pos : 0 < (n:ℝ) := by positivity
  exact ⟨mul_lt_mul_of_pos_left (by linarith only [tag_cap q hq ab,small]) pos,
    mul_lt_mul_of_pos_left (by linarith only [tag_cap q hq bc,small]) pos⟩

include hA hB hC in
theorem no_witness (hn : 0 < n) {ε : ℝ} (small : ε < gap)
    (K : Triple (Side n) → Triple (Fin 7) → ℝ) :
    ¬ Witness (P := Bool) (I := fun _ => Side n × Side n) (B := fun _ => Fin 7 × Fin 7)
      (live (change A B C)) Same (fun b => if b then ab else bc)
      (fun b => if b then ab else bc) K n (fun _ => n * ε) := by
  intro hw
  obtain ⟨h,hh,low⟩ := overlap_gap A B C hA hB hC hn small
  exact (low _ (hw.1.law hh)).1.not_ge (hw.bound hh true)

end
end Eto.Triangle
