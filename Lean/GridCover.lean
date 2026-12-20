import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
Cover a product grid by local translates of any large subset.
The count uses all words of shifts, so it needs no probability model.
-/

namespace Eto.Rebuild

private theorem grid_binomial (x y n : ℕ) :
    (x + (n+1)*y)*x^n ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (x + (n+1)*y)*x^n*(x+y) := by
        rw [pow_succ]
        exact (Nat.le_add_right _ ((n+1)*y*y*x^n)).trans_eq (by ring)
      _ ≤ _ := by rw [pow_succ (x+y) (n+1)]; exact Nat.mul_le_mul_right _ ih

private theorem grid_count {D x y L h : ℕ} (hD : 0 < D) (he : x + y = D)
    (size : D ≤ 2^h) (rank : D ≤ L*y) :
    D*x^(L*(h+1)) < D^(L*(h+1)) := by
  have half : 2*x^L ≤ D^L := by
    cases L with
    | zero => simp at rank; omega
    | succ n =>
      calc
        _ = (x+x)*x^n := by ring
        _ ≤ (x + (n+1)*y)*x^n := Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) x)
        _ ≤ _ := he ▸ grid_binomial x y n
  by_cases hx : x^(L*(h+1)) = 0
  · rw [hx, mul_zero]; exact Nat.pow_pos hD
  calc
    _ < 2^(h+1)*x^(L*(h+1)) := Nat.mul_lt_mul_of_pos_right
      (by rw [pow_succ]; omega) (Nat.pos_of_ne_zero hx)
    _ = (2*x^L)^(h+1) := by rw [mul_pow, pow_mul]
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left half _

theorem product_cover {P : Type} [Fintype P] [DecidableEq P] {I : P → Type}
    [∀ q, Fintype (I q)] [∀ q, Nonempty (I q)]
    (S : Finset (∀ q, I q)) {L h : ℕ}
    (size : Fintype.card (∀ q, I q) ≤ 2^h)
    (rank : Fintype.card (∀ q, I q) ≤ L * S.card) :
    ∃ σ : Fin (L*(h+1)) → ∀ q, Equiv.Perm (I q),
      ∀ a : ∀ q, I q, ∃ l, (fun q => σ l q (a q)) ∈ S := by
  classical
  let A := ∀ q, I q
  let m := L*(h+1)
  let e (p : P) := Fintype.equivFin (I p)
  let move (a : A) (p : P) : Equiv.Perm (I p) :=
    (e p).trans ((Equiv.addRight (e p (a p))).trans (e p).symm)
  let miss (a : A) : ℕ := if a ∈ Sᶜ then 1 else 0
  let test (a b : A) := miss (fun p => move b p (a p))
  have count (a : A) : ∑ b : A, test a b = Sᶜ.card := by
    calc
      _ = ∑ b : A, miss b := by
        refine Fintype.sum_equiv (Equiv.piCongrRight (move a)) _ _ fun b => ?_
        apply congrArg miss
        funext p
        change (e p).symm (e p (a p) + e p (b p)) = (e p).symm (e p (b p) + e p (a p))
        rw [add_comm]
      _ = _ := by
        unfold miss
        rw [← Finset.sum_filter]
        simp
        exact congrArg Finset.card (Finset.ext fun a => by simp)
  have countWord (a : A) :
      (∑ w : Fin m → A, ∏ l, test a (w l)) = Sᶜ.card^m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) b => test a b)]
    simp only [count, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_contra fail
  have bad (w : Fin m → A) : 1 ≤ ∑ a, ∏ l, test a (w l) := by
    obtain ⟨a,ha⟩ : ∃ a : A, ∀ l, (fun p => move (w l) p (a p)) ∉ S := by
      by_contra! ok
      exact fail ⟨fun l => move (w l), ok⟩
    have one : (∏ l, test a (w l)) = 1 := Finset.prod_eq_one fun l _ => by
      simp [test, miss, ha l]
    exact one ▸ Finset.single_le_sum (f := fun b => ∏ l, test b (w l))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bad w)
  rw [Finset.sum_comm] at b
  simp only [countWord, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin] at b
  exact (grid_count Fintype.card_pos (Finset.card_compl_add_card S) size rank).not_ge b

end Eto.Rebuild

#print axioms Eto.Rebuild.product_cover
