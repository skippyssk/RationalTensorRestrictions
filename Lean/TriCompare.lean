import ExactOne
import Strassen
import TriSlice
import Mathlib.Tactic.FinCases

/-!
# The triangle as a rational restriction of the diagonal

The product basis slice formula is the contraction of the same triangle
tensor as in the seven-product construction. The third leg has order k,i.
-/

namespace Eto.Triangle
noncomputable section

def tri (D : Type) [DecidableEq D] (x : Fin 3 → D × D) : ℚ :=
  if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 then 1 else 0

def diag (D : Type) [DecidableEq D] (x : Fin 3 → D) : ℚ :=
  if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem diag_sum (f : (Fin 3 → D) → ℚ) :
    (∑ x, diag D x * f x) = ∑ i : D, f (fun _ => i) := by
  symm
  refine Fintype.sum_of_injective (fun i (_ : Fin 3) => i)
    (fun _ _ eq => congrFun eq 0) _ _ ?_ ?_
  · intro x hx
    have ne : ¬(x 0 = x 1 ∧ x 1 = x 2) := by
      rintro ⟨h,k⟩
      apply hx
      refine ⟨x 1,?_⟩
      funext p
      fin_cases p
      · exact h.symm
      · rfl
      · exact k
    simp [diag,ne]
  · intro i
    simp [diag]

theorem exact_seven (n : ℕ) :
    OneStep (I := fun _ : Fin 3 => (Fin n → Fin 2) × (Fin n → Fin 2))
      (J := fun _ : Fin 3 => Fin n → Fin 7) (tri (Fin n → Fin 2)) (diag (Fin n → Fin 7)) := by
  obtain ⟨A,B,C,eq⟩ := seven n
  refine ⟨![A,B,C],fun a => ?_⟩
  rw [diag_sum]
  simpa [tri,Fin.prod_univ_three,mul_assoc] using eq (a 0) (a 1) (a 2)

theorem dyadic_seven (n : ℕ) :
    Dyadic (I := fun _ : Fin 3 => (Fin n → Fin 2) × (Fin n → Fin 2))
      (J := fun _ : Fin 3 => Fin n → Fin 7) (tri (Fin n → Fin 2)) (diag (Fin n → Fin 7)) :=
  (exact_seven n).dyadic

theorem tri_sum (f : (Fin 3 → D × D) → ℚ) :
    (∑ x, tri D x * f x) = ∑ i : D, ∑ j : D, ∑ k : D, f ![(i,j),(j,k),(k,i)] := by
  let cycle (v : D × D × D) := ![(v.1,v.2.1),(v.2.1,v.2.2),(v.2.2,v.1)]
  have inj : Function.Injective cycle := by
    intro v w he
    exact Prod.ext (congrArg (fun d : D × D => d.1) (congrFun he 0)) (congrFun he 1)
  have eq : (∑ v, f (cycle v)) = ∑ x, tri D x * f x := by
    refine Fintype.sum_of_injective cycle inj _ _ ?_ ?_
    · intro x hx
      have ne : ¬((x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1) := by
        rintro ⟨h₀,h₁,h₂⟩
        apply hx
        refine ⟨((x 0).1,x 1),?_⟩
        funext p
        fin_cases p
        · exact Prod.ext rfl h₀.symm
        · rfl
        · exact Prod.ext h₁ h₂.symm
      simp [tri,ne]
    · intro v
      simp [tri,cycle]
  rw [← eq,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,cycle]

theorem change_tri (A B C : Matrix (D × D) (D × D) ℚ) (a b c : D × D) :
    change A B C a b c =
      ∑ x : Fin 3 → D × D, tri D x * ∏ p : Fin 3, ![A,B,C] p (![a,b,c] p) (x p) := by
  rw [tri_sum]
  simp [change,Fin.prod_univ_three,mul_assoc]

end
end Eto.Triangle

#print axioms Eto.Triangle.exact_seven
#print axioms Eto.Triangle.dyadic_seven
#print axioms Eto.Triangle.tri_sum
#print axioms Eto.Triangle.change_tri
