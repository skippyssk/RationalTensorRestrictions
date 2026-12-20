import RankTransfer
import RebuildGrid
import Threshold

/-! Signed tests on full masks control the joint rank of their output slices. -/
namespace Eto.Rebuild
open Eto.FreeLeg
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

variable {P W : Type} {I J : P → Type} {n : ℕ}

abbrev Grid (I : P → Type) (n : ℕ) (p : P) := Fin n → I p

variable [DecidableEq P]
def splitWords (p : P) (I : P → Type) (n : ℕ) :
    Words I n ≃ Grid I n p × Rest p (Grid I n) :=
  (Equiv.piComm (fun (_ : Fin n) q => I q)).trans (Equiv.piSplitAt p (Grid I n))

variable [Fintype P] [∀ p, Fintype (I p)]

/-- Embed a signed relation into just one output word at p. -/
theorem onSlice (p : P) (A : W → Words I n → ℤ) (T : Words I n → ℤ)
    (h : ∀ e : Words I n → ℤ, (∀ a, |e a| ≤ 1) →
      (∀ w, ∑ a, e a * A w a = 0) → ∑ a, e a * T a = 0)
    (e : Rest p (Grid I n) → ℤ) (small : ∀ j, |e j| ≤ 1)
    (kill : ∀ s : W × Grid I n p,
      ∑ a, e a * A s.1 ((splitWords p I n).symm (s.2,a)) = 0) (i : Grid I n p) :
    ∑ a, e a * T ((splitWords p I n).symm (i,a)) = 0 := by
  classical
  let E := splitWords p I n
  let f (a : Words I n) := if (E a).1 = i then e (E a).2 else 0
  have bound (a) : |f a| ≤ 1 := by
    unfold f
    split
    · exact small _
    · simp
  have eval (g : Words I n → ℤ) :
      (∑ a, f a * g a) = ∑ a, e a * g (E.symm (i,a)) := by
    rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
    simp only [f,Equiv.apply_symm_apply,ite_mul,zero_mul]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j ne
      simp [ne]
  rw [← eval]
  exact h _ bound (fun w => (eval _).trans (kill (w,i)))

abbrev castArray (t : (∀ q, I q) → ℤ) := fun a => (t a : ℚ)

variable [∀ p, Fintype (J p)]
abbrev castMasks (M : W → SiteMatrices I J n) : W → KMatrix ℚ I J n :=
  fun w p i j => (M w p i j : ℚ)

def outputRows (p : P) (u : (∀ q, J q) → ℤ) (M : W → SiteMatrices I J n)
    (s : W × Grid I n p) (a : Rest p (Grid I n)) : ℤ :=
  contract u (M s.1) ((splitWords p I n).symm (s.2,a))

def freeRows (p : P) (y : (∀ q, J q) → ℚ) (M : W → KMatrix ℚ I J n)
    (s : W × Grid J n p) : Rest p (Grid I n) → ℚ :=
  partialRow p (powGrid y n) M s.1 s.2

omit [∀ p, Fintype (I p)] in
theorem expandRow (p : P) (u : (∀ q, J q) → ℤ) (M : W → SiteMatrices I J n)
    (s : W × Grid I n p) (a : Rest p (Grid I n)) :
    (outputRows p u M s a : ℚ) =
      ∑ j : Grid J n p, castMasks M s.1 p s.2 j * freeRows p (castArray u) (castMasks M) (s.1,j) a := by
  let v := (Equiv.piSplitAt p (Grid I n)).symm (s.2,a)
  let N : Unit → KMatrix ℚ I J n := fun _ => castMasks M s.1
  have act := action p (powGrid (castArray u) n) N (fun _ => castMasks M s.1 p) v
  have vp : v p = s.2 := congrArg Prod.fst ((Equiv.piSplitAt p (Grid I n)).apply_symm_apply (s.2,a))
  have vr : (fun q : {q // q ≠ p} => v q.val) = a :=
    congrArg Prod.snd ((Equiv.piSplitAt p (Grid I n)).apply_symm_apply (s.2,a))
  simp only [N,Function.update_eq_self,Fintype.sum_prod_type,Fintype.sum_unique,vp,vr] at act
  refine Eq.trans ?_ act
  simp only [outputRows,contract,Int.cast_sum,Int.cast_mul,Int.cast_prod]
  refine Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) q => J q)) _ _ fun b => ?_
  rfl

variable [Fintype W]
theorem rankFree (p : P) (u : (∀ q, J q) → ℤ) (M : W → SiteMatrices I J n) :
    (Matrix.of fun s a => (outputRows p u M s a : ℚ)).rank ≤
      (Matrix.of (freeRows p (castArray u) (castMasks M))).rank := by
  classical
  let A : Matrix (W × Grid I n p) (W × Grid J n p) ℚ :=
    Matrix.of fun s r => if r.1 = s.1 then castMasks M s.1 p s.2 r.2 else 0
  let B := Matrix.of (freeRows p (castArray u) (castMasks M))
  have eq : (Matrix.of fun s a => (outputRows p u M s a : ℚ)) = A * B := by
    ext s a
    rw [Matrix.of_apply,expandRow,Matrix.mul_apply,Fintype.sum_prod_type]
    simp [A,B,ite_mul]
  rw [eq]
  exact Matrix.rank_mul_le_right _ _

theorem signedRank (p : P) (t : (∀ q, I q) → ℤ) (u : (∀ q,J q) → ℤ)
    (M : W → SiteMatrices I J n) {h : ℕ} (size : Fintype.card (Rest p (Grid I n)) ≤ 2^h)
    (bit : ∀ w q i j, M w q i j = 0 ∨ M w q i j = 1)
    (tests : ∀ e : Words I n → ℤ, (∀ a, |e a| ≤ 1) →
      (∀ w, ∑ a, e a * contract u (M w) a = 0) → ∑ a, e a * tpow t n a = 0) :
    (Matrix.of (slice p (powGrid (castArray t) n))).rank ≤
      (h + rate u * n + 2) * (Matrix.of (freeRows p (castArray u) (castMasks M))).rank := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (rankFree p u M))
  apply rankTransfer (outputRows p u M) _ _ (bits_usable (m := rate u * n) size)
  · intro e he hz i
    have k := onSlice p (fun w => contract u (M w)) (tpow t n) tests e he hz i
    have r : ∑ a, (e a : ℚ) * ((tpow t n ((splitWords p I n).symm (i,a)) : ℤ) : ℚ) = 0 := by
      exact_mod_cast k
    simp only [tpow_apply,Int.cast_prod] at r
    exact r
  · intro s a
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    exact (ShortMasks.contract_bound u (M s.1) (bit s.1) _).trans
      (pow_le_pow_left₀ (by positivity) (mass_rate u) _)

end
end Eto.Rebuild

#print axioms Eto.Rebuild.signedRank
