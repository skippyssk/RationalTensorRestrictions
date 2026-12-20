import BallBase

/-! # Adding a second set of slots for a signed permutation code -/

namespace Eto.PermTest
open Trains Finset
open scoped Classical
noncomputable section

variable {P : Type} {I J : P → Type} {d q : ℕ}

def firstSlot (i : Fin d) : Fin (d+d) := finSumFinEquiv (Sum.inl i)
def lastSlot (i : Fin d) : Fin (d+d) := finSumFinEquiv (Sum.inr i)

def splice (z : GroupAt P d × Equiv.Perm (Fin d)) : GroupAt P (d+d) :=
  fun p => finSumFinEquiv.permCongr ((z.1 p).sumCongr z.2)

theorem splice_first (z : GroupAt P d × Equiv.Perm (Fin d)) (p : P) (i : Fin d) :
    splice z p (firstSlot i) = firstSlot (z.1 p i) := by
  change finSumFinEquiv (((z.1 p).sumCongr z.2) (finSumFinEquiv.symm
    (finSumFinEquiv (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem splice_last (z : GroupAt P d × Equiv.Perm (Fin d)) (p : P) (i : Fin d) :
    splice z p (lastSlot i) = lastSlot (z.2 i) := by
  change finSumFinEquiv (((z.1 p).sumCongr z.2) (finSumFinEquiv.symm
    (finSumFinEquiv (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem splice_inj [Nonempty P] :
    Function.Injective (splice (P := P) (d := d)) := by
  intro x y eq
  apply Prod.ext
  · funext p
    apply Equiv.ext
    intro i
    have e := congrArg (fun z : GroupAt P (d+d) => z p (firstSlot i)) eq
    change splice x p (firstSlot i) = splice y p (firstSlot i) at e
    rw [splice_first,splice_first] at e
    exact Sum.inl.inj (finSumFinEquiv.injective e)
  · obtain ⟨p⟩ := ‹Nonempty P›
    apply Equiv.ext
    intro i
    have e := congrArg (fun z : GroupAt P (d+d) => z p (lastSlot i)) eq
    change splice x p (lastSlot i) = splice y p (lastSlot i) at e
    rw [splice_last,splice_last] at e
    exact Sum.inr.inj (finSumFinEquiv.injective e)

/-- Use weight w(σ,τ) on the two disjoint parts and zero everywhere else. -/
def spliceSum (w : GroupAt P d → Equiv.Perm (Fin d) → ℤ)
    (z : GroupAt P (d+d)) : ℤ :=
  Function.extend splice (fun y => w y.1 y.2) (fun _ => 0) z

theorem spliceSum_bound [Nonempty P] {w : GroupAt P d → Equiv.Perm (Fin d) → ℤ}
    (h : ∀ σ τ, |w σ τ| ≤ 1) (z : GroupAt P (d+d)) : |spliceSum w z| ≤ 1 := by
  unfold spliceSum
  by_cases hz : ∃ x, splice x = z
  · obtain ⟨x,rfl⟩ := hz
    rw [Function.Injective.extend_apply splice_inj]
    exact h _ _
  · rw [Function.extend_apply' _ _ _ hz]
    decide

theorem spliceSum_apply [Fintype P] [DecidableEq P] [Nonempty P]
    (w : GroupAt P d → Equiv.Perm (Fin d) → ℤ) (F : GroupAt P (d+d) → ℤ) :
    ∑ z, spliceSum w z * F z = ∑ σ, ∑ τ, w σ τ * F (splice (σ,τ)) := by
  symm
  refine (Fintype.sum_prod_type (fun y : GroupAt P d × Equiv.Perm (Fin d) =>
    w y.1 y.2 * F (splice y))).symm.trans ?_
  apply Fintype.sum_of_injective splice splice_inj
  · intro z hz
    rw [spliceSum,Function.extend_apply' _ _ _ hz,zero_mul]
  · intro y
    rw [spliceSum,Function.Injective.extend_apply splice_inj]

theorem splice_profile (v : Fin (d+d) → Fin q → Entry J → ℤ)
    (x : Fin (d+d) → Words J q) (σ : GroupAt P d) (τ : Equiv.Perm (Fin d)) :
    profile v x (splice (σ,τ)) =
    profile (v ∘ firstSlot) (x ∘ firstSlot) σ *
      (∏ i : Fin d, ∏ a, v (lastSlot i) a (x (lastSlot (τ i)) a)) := by
  unfold profile
  rw [← Equiv.prod_comp (finSumFinEquiv (m := d) (n := d)),Fintype.prod_sum_type]
  congr 1
  · apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro a _
    change v (firstSlot i) a (act (splice (σ,τ)) x (firstSlot i) a) = _
    apply congrArg (v (firstSlot i) a)
    funext p
    unfold act
    rw [splice_first]
    rfl
  · apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro a _
    change v (lastSlot i) a (act (splice (σ,τ)) x (lastSlot i) a) = _
    apply congrArg (v (lastSlot i) a)
    funext p
    unfold act
    rw [splice_last]

end
end Eto.PermTest
