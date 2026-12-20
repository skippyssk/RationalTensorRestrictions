import Subadd
import KernelLaw
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A complete pair of independent row systems detects each label on
the shared diagonal. A law uniform on representatives of the labels
therefore attains the full logarithmic cost. -/

namespace Eto.Loss
open Eto.Gibbs Eto.Joint Submodule

theorem row_pairing {D : Type} [Fintype D] (b r : D → D → ℤ)
    (hb : LinearIndependent ℚ (fun i j => (b i j : ℚ)))
    (hr : LinearIndependent ℚ (fun i j => (r i j : ℚ))) (i : D) :
    ∃ k, ∑ x, b i x * r k x ≠ 0 := by
  classical
  by_contra! h
  have annih (f : D → ℚ) : ∑ x, (b i x : ℚ) * f x = 0 := by
    have hf : f ∈ span ℚ (Set.range (fun k x => (r k x : ℚ))) := by
      rw [hr.span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℚ).symm]
      exact mem_top
    induction hf using span_induction with
    | mem f hf =>
      obtain ⟨k,rfl⟩ := hf
      dsimp only
      exact_mod_cast h k
    | zero => simp
    | add f g _ _ hf hg => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hf,hg,add_zero]
    | smul a f _ hf =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (b i _ : ℚ) a,← Finset.mul_sum,hf,mul_zero]
  apply hb.ne_zero i
  funext j
  simpa using annih (fun x => if x = j then 1 else 0)

/-- If every label occurs among the live rows, some supported probability
law attains the entropy of the uniform distribution on labels. -/
theorem row_entropy {X D : Type} [Fintype X] [Fintype D] [Nonempty D]
    (f : X → D) (s : X → Prop) (hs : ∀ i, ∃ x, f x = i ∧ s x) :
    ∃ h, Law h s ∧ H h f = Real.log (Fintype.card D : ℝ) := by
  classical
  choose a ha sa using hs
  let h (x : X) := if a (f x) = x then (Fintype.card D : ℝ)⁻¹ else 0
  have hm (d : D) : marg h f d = (Fintype.card D : ℝ)⁻¹ := by
    unfold marg
    rw [Finset.sum_eq_single (a d)]
    · simp [h,ha]
    · intro x hx ne
      simp [h,(Finset.mem_filter.mp hx).2,Ne.symm ne]
    · simp [ha]
  have pos : (Fintype.card D : ℝ) ≠ 0 := by positivity
  refine ⟨h,⟨?_,?_,?_⟩,?_⟩
  · intro x
    unfold h
    split <;> positivity
  · simpa [hm,pos] using (marg_sum h f (fun _ => 1)).symm
  · intro x hx
    by_cases eq : a (f x) = x
    · exact eq ▸ sa (f x)
    · exact (hx (by simp [h,eq])).elim
  · simp only [H,entropy,hm,Real.log_inv,neg_mul_neg,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ pos,one_mul]

end Eto.Loss

#print axioms Eto.Loss.row_pairing
#print axioms Eto.Loss.row_entropy
