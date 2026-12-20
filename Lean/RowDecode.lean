import RowGram

/-! At each modulus read a bounded number of small integer vectors. Both those vectors and the rational reconstruction coefficients can vary. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {X W D : Type} [Fintype X] [Fintype W] [Fintype D] {a d k b R : ℕ}

def MatchMod (A : W → X → ℤ) (v : X → ℤ) (R : ℕ) : Prop :=
  ∃ b : W → ℤ, ∀ x, (R:ℤ) ∣ v x - ∑ i, b i*A i x

def Recover (A : W → X → ℤ) (t : X → ℤ) (k a R : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (V : D → X → ℤ),
    Fintype.card D ≤ 2^a ∧ (∀ j x, |V j x| ≤ 2^k) ∧
    (∀ j, MatchMod A (V j) R) ∧ rat t ∈ hull V

omit [Fintype X] in
theorem combine {A : W → X → ℤ} {V : D → X → ℤ}
    (h : ∀ j, MatchMod A (V j) R) (z : D → ℤ) :
    MatchMod A (fun x => ∑ j, z j * V j x) R := by
  choose c hc using h
  refine ⟨fun w => ∑ j, z j * c j w,fun x => ?_⟩
  simp only [sum_mul,mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => z j * (c j i * A i x)),
      ← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rw [← mul_sum,← mul_sub]
  exact dvd_mul_of_dvd_right (hc j x) _

theorem forcing {A : W → X → ℤ} {t : X → ℤ} (dc : Fintype.card X ≤ 2^d)
    (h : Recover A t k a R) :
    MatchMod A (fun x => (((2^denomBits a d k).factorial:ℕ):ℤ) * t x) R := by
  obtain ⟨D,fD,V,ac,ha,modulo,inside⟩ := h
  obtain ⟨z,hz⟩ := fixed_clear V inside ac dc ha
  simp_rw [hz]
  exact combine modulo z

open Matrix in
theorem gram_scale (A : D → X → ℤ) (v : X → ℤ) (z : ℤ) :
    gram A (fun x => z * v x) = z * gram A v * z := by
  let M : Matrix (Option D) (Option D) ℤ :=
    diagonal (fun i => i.elim z (fun _ => 1))
  have eq : joined A (fun x => z * v x) = joined A v * M := by
    ext x i
    cases i <;> simp [M,joined,Matrix.mul_diagonal,mul_comm]
  have det : M.det = z := by
    simp [M,det_diagonal,Fintype.prod_option]
  rw [Lift.gram,eq,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (joined A v)ᵀ,
    det_mul,det_mul,det_transpose,det,Lift.gram,mul_assoc]



/-- A single divisor works for every support bound and every admissible list. -/
theorem exceptional {A : W → X → ℤ} {t : X → ℤ}
    (wc : Fintype.card W + 1 ≤ 2^b) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) (ht : ∀ x, |t x| ≤ 2^k) (bad : rat t ∉ hull A) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 2^denomBits b d k ∧
      ∀ a R, Recover A t k a R → R ∣ (2^denomBits a d k).factorial * E *
        (2^denomBits a d k).factorial := by
  obtain ⟨B,f,inj,eq,li⟩ := exists_linearIndependent' ℚ (rat ∘ A)
  let := Fintype.ofInjective f inj
  let L := A ∘ f
  have e : hull L = hull A := eq
  have ac := (Nat.add_le_add_right (Fintype.card_le_of_injective _ inj) 1).trans wc
  have ne : gram L t ≠ 0 := (gram_iff (A := L) li t).mpr (by rwa [e])
  refine ⟨(gram L t).natAbs,Int.natAbs_pos.mpr ne,gram_bound L t ac dc (fun i => ha (f i)) ht,
    fun a R h => ?_⟩
  let z : ℤ := (((2^denomBits a d k).factorial:ℕ):ℤ)
  have he := gram_divisor (A := L) li e (v := fun x => z * t x) (R := R) (forcing dc h)
  simpa only [z,gram_scale,Int.natAbs_mul,Int.natAbs_natCast] using he

theorem large_prime {A : W → X → ℤ} {t : X → ℤ}
    (wc : Fintype.card W + 1 ≤ 2^b) (dc : Fintype.card X ≤ 2^d)
    (ha : ∀ i x, |A i x| ≤ 2^k) (ht : ∀ x, |t x| ≤ 2^k) (bad : rat t ∉ hull A) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 2^denomBits b d k ∧ ∀ a p : ℕ, p.Prime →
      2^denomBits a d k < p → Recover A t k a p → p ∣ E := by
  obtain ⟨E,pos,le,main⟩ := exceptional wc dc ha ht bad
  refine ⟨E,pos,le,fun a p hp big h => ?_⟩
  have no : ¬ p ∣ (2^denomBits a d k).factorial :=
    fun dv => big.not_ge ((hp.dvd_factorial).mp dv)
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp (main a p h)).resolve_right no)).resolve_left no

end
end Eto.Rows
