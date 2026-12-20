import SignedTransfer
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fixed powers in the modular comparison

Reindex m*q individual positions as m rows of q positions. At broadcast
divisor c*q the original copy bound becomes exactly the required bound
at divisor c. The larger precision can be weakened and the linear height
constant is multiplied by q.
-/

namespace Eto.Support
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.RankCircuits.Modular
open Filter

/-- Row-major packing of positions into words of words. -/
def pack (m q : ℕ) (D : Type) : (Fin (m*q) → D) ≃ (Fin m → Fin q → D) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl D)).trans (Equiv.curry _ _ _)

variable {P : Type} {I J : P → Type} {m q : ℕ}

/-- Evaluating a power of a power agrees with evaluating the flat word. -/
theorem entry_pack (t : (∀ p,I p) → ℤ) (x : Grid I (m*q)) :
    entry (I := fun p => Fin q → I p) (entry t)
      (fun p => pack m q (I p) (x p)) = entry t x := by
  change _ = ∏ i, t (fun p => x p i)
  rw [← finProdFinEquiv.prod_comp (fun i => t (fun p => x p i)),
    Fintype.prod_prod_type]
  rfl

private def flatten (I : P → Type) (m q : ℕ) :
    Words (fun p => Fin q → I p) m ≃ Words I (m*q) :=
  ((transpose _ _).symm.trans
    (Equiv.piCongrRight fun p => (pack m q (I p)).symm)).trans (transpose _ _)

private theorem flatten_local (I : P → Type) (m q : ℕ) :
    ((cart (fun p => Fin q → I p)).pow m).Local
      ((cart I).pow (m*q)) (flatten I m q) := by
  intro p x y h i p' e
  subst p'
  have eq : (fun j => x j p) = (fun j => y j p) := funext fun j => h j p rfl
  exact congrFun (congrArg (pack m q (I p)).symm eq) i

private theorem flatten_entry (t : (∀ p,I p) → ℤ)
    (x : Words (fun p => Fin q → I p) m) :
    tpow (fun a => (entry t a : ℚ)) m x =
      tpow (fun a => (t a : ℚ)) (m*q) (flatten I m q x) := by
  rw [tpow_apply,tpow_apply,← Int.cast_prod,← Int.cast_prod]
  have e := entry_pack (m := m) (q := q) t
    (fun p => (pack m q (I p)).symm (fun i => x i p))
  simp only [Equiv.apply_symm_apply] at e
  exact congrArg (fun z : ℤ => (z : ℚ)) e

variable [Fintype P] [DecidableEq P] [∀ p,Fintype (J p)]

/-- The dyadic comparison is stable under any fixed positive tensor power. -/
theorem dyadic_power {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ))) (q : ℕ) (hq : 0 < q) :
    Dyadic (I := fun p => Fin q → I p) (J := fun p => Fin q → J p)
      (fun x => (entry t x : ℚ)) (fun y => (entry u y : ℚ)) := by
  apply dyadic_of_comparison
  intro c hc
  obtain ⟨k,hk⟩ := (comparison_of_dyadic h).get c (Nat.mul_pos hc hq)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hk
  refine ⟨k*q,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmq := Nat.le_mul_of_pos_right m hq
  have g := hN (m*q) (hm.trans hmq)
  have scale : k*(m*q) = k*q*m := by rw [mul_comm m q,mul_assoc]
  rw [Nat.mul_div_mul_right _ _ hq,scale] at g
  exact (g.mono (Nat.mul_le_mul_left c hmq) le_rfl le_rfl).pull_eq
    (flatten I m q) (flatten_local I m q) (flatten J m q) (flatten_local J m q)
    (flatten_entry t) (flatten_entry u)

end
end Eto.Support

#print axioms Eto.Support.entry_pack
#print axioms Eto.Support.dyadic_power
