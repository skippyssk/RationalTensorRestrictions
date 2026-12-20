import SignedSlices
import Hub

/-! A central site that distinguishes every remaining configuration
still does so at every power, with an explicit left inverse. -/
namespace Eto.Rebuild
open Eto.FreeLeg Eto.Incidence

variable {P : Type} [Fintype P] [DecidableEq P] {I : P → Type}

def toLeaves (p : P) (I : P → Type) : Rest p I ≃ Hub.Leaves p I where
  toFun a q := a ⟨q.val,Finset.notMem_singleton.mp (Finset.mem_compl.mp q.property)⟩
  invFun a q := a ⟨q.val,Finset.mem_compl.mpr (Finset.notMem_singleton.mpr q.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def unword (p : P) (I : P → Type) (n : ℕ) :
    Rest p (Grid I n) ≃ (Fin n → Rest p I) :=
  Equiv.piComm (fun (q : {q // q ≠ p}) (_ : Fin n) => I q.val)

variable [∀ q,Fintype (I q)]
theorem rest_size (p : P) (I : P → Type) [∀ q,Fintype (I q)] (n : ℕ) :
    Fintype.card (Rest p (Grid I n)) ≤ 2 ^ (Fintype.card (Rest p I) * n) := by
  rw [Fintype.card_congr (unword p I n),Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n

omit [Fintype P] [∀ q,Fintype (I q)] in
theorem pow_slices (p : P) (x : (∀ q,I q) → ℚ) (n : ℕ) (i : Grid I n p)
    (a : Rest p (Grid I n)) :
    slice p (powGrid x n) i a = ∏ k, slice p x (i k) (unword p I n a k) := by
  obtain ⟨v,h⟩ := (Equiv.piSplitAt p (Grid I n)).surjective (i,a)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rw [slice_entry]
  exact Finset.prod_congr rfl fun k _ => (slice_entry p x (fun q => v q k)).symm

open scoped Classical
theorem slice_read (p : P) (x : (∀ q,I q) → ℚ) (full : Hub.Full p x) :
    ∃ F : Rest p I → I p → ℚ, ∀ a b, (∑ i, F a i * slice p x i b) =
      if a = b then 1 else 0 := by
  classical
  obtain ⟨L,hL⟩ := full_columns (flatten {p} x) full
  let E := toLeaves p I
  let H := Hub.row p I
  refine ⟨fun a i => L (E a) (H.symm i), ?_⟩
  intro a b
  have eq : ∀ i, flatten {p} x (H.symm i) (E b) = slice p x i b := by
    intro i
    obtain ⟨v,h⟩ := (Equiv.piSplitAt p I).surjective (i,b)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have r : H.symm (v p) = fun q : ↥({p} : Finset P) => v q.val := by
      apply H.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [slice_entry, r]
    exact flatten_entry {p} x v
  have e := congrArg (fun N => N (E a) (E b)) hL
  change (L * flatten {p} x) (E a) (E b) = (1 : Matrix _ _ ℚ) (E a) (E b) at e
  rw [Matrix.mul_apply, ← Equiv.sum_comp H.symm, Matrix.one_apply] at e
  simpa only [eq, EmbeddingLike.apply_eq_iff_eq] using e

/-- A nonzero uniform clearing factor has no effect on the result. -/
theorem full_power (p : P) {x v : (∀ q,I q) → ℚ} {d : ℚ}
    (full : Hub.Full p x) (hd : d ≠ 0) (clear : ∀ a, x a * d = v a) (n : ℕ) :
    Fintype.card (Rest p (Grid I n)) ≤ (Matrix.of (slice p (powGrid v n))).rank := by
  classical
  obtain ⟨F,hF⟩ := slice_read p x full
  let E := unword p I n
  let L : Matrix (Rest p (Grid I n)) (Grid I n p) ℚ :=
    Matrix.of fun a i => ∏ k, F (E a k) (i k) / d
  let M := Matrix.of (slice p (powGrid v n))
  have eq : L * M = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply]
    have v' (i : I p) (b : Rest p I) : slice p v i b = slice p x i b * d :=
      (clear _).symm
    have ev (k : Fin n) (i : I p) :
        F (E a k) i / d * slice p v i (E b k) = F (E a k) i * slice p x i (E b k) := by
      rw [v']
      field_simp
    calc
      _ = ∑ i : Grid I n p, ∏ k, F (E a k) (i k) * slice p x (i k) (E b k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [L,M,Matrix.of_apply,pow_slices,← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => ev k (i k)
      _ = ∏ k, ∑ i, F (E a k) i * slice p x i (E b k) :=
        (Fintype.prod_sum (fun k i => F (E a k) i * slice p x i (E b k))).symm
      _ = _ := by simp [hF,Fintype.prod_ite_zero,← funext_iff]
  have le := Matrix.rank_mul_le_right L M
  rwa [eq,Matrix.rank_one] at le

end Eto.Rebuild
#print axioms Eto.Rebuild.full_power
