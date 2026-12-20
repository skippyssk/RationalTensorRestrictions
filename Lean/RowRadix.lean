import RowCarry

/-! Spend additional bits per lift on larger digits. One list of n+2 lifts works for the entire array at a modulus. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {X W : Type} [Fintype W] {A : W → X → ℤ} {t : X → ℤ} {m a q k R : ℕ}

theorem digits {n : ℕ} {B x : ℤ} (pos : 0 < B) (lo : 0 ≤ x) (hi : x < B^n) :
    ∃ w : Fin n → ℤ, (∀ i, 0 ≤ w i ∧ w i < B) ∧
      x = ∑ i : Fin n, B^i.val * w i := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => 0,fun i => Fin.elim0 i,?_⟩
    simp at hi ⊢
    omega
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨w,hw,eq⟩ := ih (Int.ediv_nonneg lo pos.le) ((Int.ediv_lt_iff_lt_mul pos).mpr hi)
    refine ⟨Fin.cons (x % B) w,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
      | succ i => exact hw i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,Fin.cons_succ,
      pow_succ',mul_assoc,← mul_sum,← eq]
    exact (Int.emod_add_mul_ediv x B).symm

def Grouped (A : W → X → ℤ) (t : X → ℤ) (k n R : ℕ) : Prop :=
  ∃ (V : Option (Option (Fin n)) → X → ℤ) (z : Option (Option (Fin n)) → ℤ),
    (∀ j x, |V j x| ≤ 2^k) ∧ (∀ j, MatchMod A (V j) R) ∧
    ∀ x, (R:ℤ)*t x = ∑ j, z j * V j x

theorem grouped_of_tight {n e : ℕ}
    (h : Tight A t m R) (split : m ≤ e*n)
    (cap : ∀ x, ∑ i, |A i x| ≤ 2^k) : Grouped A t (e+k) n R := by
  obtain ⟨v,z,b,hb,hv,hz,eq⟩ := h
  let B := (2:ℤ)^e
  have pos : 0 < B := by unfold B; positivity
  have lim (i) : b i < B^n := by
    unfold B
    rw [← pow_mul]
    exact (hb i).2.trans_le (pow_le_pow_right₀ (by norm_num) split)
  choose w hw ew using fun i => digits pos (hb i).1 (lim i)
  let Y (j : Fin n) (x : X) := ∑ i, w i j * A i x
  let V : Option (Option (Fin n)) → X → ℤ := fun j => j.elim v (fun l => l.elim z Y)
  let g : Option (Option (Fin n)) → ℤ :=
    fun j => j.elim 1 (fun l => l.elim (2^m) (fun i => B^i.val))
  refine ⟨V,g,?_,?_,?_⟩
  · have le (x) : ∑ i, |A i x| ≤ 2^(e+k) :=
      (cap x).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
    rintro (_|(_|j)) x
    · exact (hv.1 x).trans (le x)
    · exact (hz.1 x).trans (le x)
    rw [pow_add]
    apply (linear_cap (w := fun i => w i j) (fun i => hw i j) A x).trans
    exact mul_le_mul (show B-1 ≤ B by omega) (cap x)
      (sum_nonneg (fun i _ => abs_nonneg _)) pos.le
  · rintro (_|(_|j))
    · exact hv.2
    · exact hz.2
    exact ⟨fun i => w i j,fun x => by simp [V,Y]⟩
  · intro x
    simp only [Fintype.sum_option,V,g,Option.elim_none,Option.elim_some,one_mul,eq,
      add_assoc,Y,mul_sum]
    rw [sum_comm (f := fun j i => B^(Fin.val j) * (w i j * A i x))]
    simp only [ew,sum_mul,mul_assoc]


end
end Eto.Rows
