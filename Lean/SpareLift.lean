import DisjointLift
import SpareRate

/-! A signed permutation sum acting as a prescribed scalar on all arrays. -/
namespace Eto.PermTest
open Finset
open scoped Classical

theorem spare_lift (U : Type) [Fintype U] {a c b q : ℕ} (hq : 0 < q)
    (hb : 2^(liftCost a c*q) ≤ b) (hu : Fintype.card U ≤ 2^(c*q))
    (z : ℤ) (hz : |z| ≤ 2^(a*q*(b+b))) :
    ∃ w : Equiv.Perm (Fin (b+b)) → ℤ, (∀ τ, |w τ| ≤ 1) ∧
      (∀ (x : Fin (b+b) → U) (f : (Fin (b+b) → U) → ℤ),
        ∑ τ, w τ * f (x ∘ τ) = z * f x) := by
  let X := Fin (b+b) → U
  let G := Equiv.Perm (Fin (b+b))
  let A (τ : G) (p : X × X) : ℤ := if p.1 ∘ τ = p.2 then 1 else 0
  have binary (τ : G) (p : X × X) : A τ p = 0 ∨ A τ p = 1 := by
    unfold A
    split <;> simp
  have invar (w : G → ℤ) (v : G) (h : ∀ p, ∑ τ, w τ * A τ p = 0) :
      ∀ p, ∑ τ, w τ * A (v*τ) p = 0 :=
    fun p => h (p.1 ∘ v,p.2)
  have dim : Fintype.card (X × X) ≤ 2^(2*c*(q*(b+b))) := by
    have card : Fintype.card X ≤ 2^(c*q*(b+b)) := by
      rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
      exact Nat.pow_le_pow_left hu _
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul card card).trans
    rw [← pow_add]
    exact le_of_eq (congrArg ((2:ℕ) ^ ·) (by ring))
  obtain ⟨M,sz,room⟩ := spare_capacity hq hb dim
  have size : (2*(2^(a*q*(b+b))*M)+1)*M ≤ Fintype.card G := by
    rw [Fintype.card_perm,Fintype.card_fin]
    exact sz
  obtain ⟨w,small,_,op⟩ := many_lift A binary invar size room z (by simpa using hz)
  refine ⟨w,small,fun x f => ?_⟩
  have expand (τ : G) : ∑ y : X, A τ (x,y) * f y = f (x ∘ τ) := by
    simp [A,ite_mul]
  calc
    _ = ∑ τ : G, w τ * ∑ y : X, A τ (x,y) * f y := by simp_rw [expand]; rfl
    _ = ∑ y : X, (∑ τ : G, w τ * A τ (x,y)) * f y := by
      simp only [mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = z * ∑ y : X, A 1 (x,y) * f y := by simp only [op,mul_assoc,mul_sum]
    _ = _ := by rw [expand]; rfl

end Eto.PermTest

#print axioms Eto.PermTest.spare_lift
