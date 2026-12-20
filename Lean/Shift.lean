import Mathlib

/-! Three-site obstruction to changing one matrix per term, even allowing independent choices and unrestricted finite sums. -/
namespace Eto.Rows
open Finset
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] {D : ℕ}

structure Labels (G : Type) [AddCommGroup G] (D : ℕ) where
  a : Fin (D+1) → G
  b : Fin (D+1) → G
  ha : Function.Injective a
  hb : Function.Injective b
  hc : Function.Injective (fun i => b i - a i)

variable (S : Labels G D)

def lane (j : Fin (D+1)) (x y z : G) : ℚ :=
  if y = x + S.a j ∧ z = x + S.b j then 1 else 0

/-- The sum of any three replacements of a single matrix. M, N and O are
matrices on the whole local word. -/
def changeAt (j : Fin (D+1)) (M N O : G → G → ℚ) (x y z : G) : ℚ :=
  (if z-y = S.b j - S.a j then M x (y-S.a j) else 0) +
  (if z-x = S.b j then N y (x+S.a j) else 0) +
  (if y-x = S.a j then O z (x+S.b j) else 0)

def score (V : G → G → G → ℚ) : ℚ :=
  ∑ i, 2^i.val * ∑ x, V x (x+S.a i) (x+S.b i)

omit [Fintype G] in
theorem diagonal_value (i j : Fin (D+1)) (M N O : G → G → ℚ) (x : G) :
    changeAt S j M N O x (x+S.a i) (x+S.b i) =
      if i = j then M x x + N (x+S.a i) (x+S.a i) + O (x+S.b i) (x+S.b i) else 0 := by
  have h : x+S.b i-(x+S.a i) = S.b i-S.a i := by abel
  by_cases eq : i = j
  · subst i
    simp [changeAt,h]
  have h₁ := S.ha.ne eq
  have h₂ := S.hb.ne eq
  have h₃ : S.b i - S.a i ≠ S.b j - S.a j := S.hc.ne eq
  simp [changeAt,h,h₁,h₂,h₃,eq]

theorem score_change (j : Fin (D+1)) (M N O : G → G → ℚ) :
    score S (changeAt S j M N O) =
    2^j.val * ((∑ x, M x x) + (∑ y, N y y) + (∑ z, O z z)) := by
  unfold score
  rw [sum_eq_single j]
  · simp only [diagonal_value,ite_true,sum_add_distrib]
    have e : ∑ x, N (x+S.a j) (x+S.a j) = ∑ y, N y y :=
      Equiv.sum_comp (Equiv.addRight (S.a j)) (fun y => N y y)
    have e' : ∑ x, O (x+S.b j) (x+S.b j) = ∑ z, O z z :=
      Equiv.sum_comp (Equiv.addRight (S.b j)) (fun z => O z z)
    rw [e,e']
  · intro i _ ne
    simp [diagonal_value,ne]
  simp

theorem score_lane (j : Fin (D+1)) : score S (lane S j) = 2^j.val * Fintype.card G := by
  unfold score
  rw [sum_eq_single j]
  · simp [lane]
  · intro i _ ne
    simp [lane,S.ha.ne ne]
  simp

def edit (i : Fin D) (M N O : G → G → ℚ) (x y z : G) : ℚ :=
  2*changeAt S i.castSucc M N O x y z - changeAt S i.succ M N O x y z

theorem score_edit (i : Fin D) (M N O : G → G → ℚ) :
    score S (edit S i M N O) = 0 := by
  have e : score S (edit S i M N O) =
      2*score S (changeAt S i.castSucc M N O) - score S (changeAt S i.succ M N O) := by
    simp only [score,edit,sum_sub_distrib,← mul_sum,mul_sub]
    simp only [mul_sum,mul_left_comm (2:ℚ)]
  rw [e,score_change,score_change,Fin.val_succ,Fin.val_castSucc,pow_succ]
  ring

theorem mixed_impossible {W : Type} [Fintype W] (f : W → Fin D)
    (M N O : W → G → G → ℚ) :
    ¬ ∀ x y z, lane S 0 x y z = ∑ w, edit S (f w) (M w) (N w) (O w) x y z := by
  intro eq
  have h : score S (lane S 0) = ∑ w, score S (edit S (f w) (M w) (N w) (O w)) := by
    unfold score
    simp_rw [eq,← sum_comm (s := univ) (t := univ) (f := fun w x =>
      edit S (f w) (M w) (N w) (O w) x (x+S.a _) (x+S.b _))]
    simp_rw [mul_sum]
    exact sum_comm
  rw [score_lane] at h
  simp only [score_edit,sum_const_zero] at h
  exact (by positivity : (2:ℚ)^(0:Fin (D+1)).val * Fintype.card G ≠ 0) h


def traceOn (E : G → G → G → ℤ) (i : Fin (D+1)) : ℤ :=
  ∑ x, E x (x+S.a i) (x+S.b i)

theorem short_chain (f : Fin (D+1) → ℤ)
    (blind : ∀ i : Fin D, 2*f i.castSucc - f i.succ = 0)
    (bound : |f (Fin.last D)| < 2^D) : f 0 = 0 := by
  have grow (i : Fin (D+1)) : f i = 2^i.val * f 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.val_succ,pow_succ',mul_assoc,← Fin.val_castSucc i,← ih]
      linarith [blind i]
  rw [grow (Fin.last D),Fin.val_last,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^D)] at bound
  by_contra ne
  exact bound.not_ge (le_mul_of_one_le_right (by positivity) (Int.one_le_abs ne))

theorem chain_blind (E : G → G → G → ℤ) (m : ℕ)
    (small : (Fintype.card G:ℤ)*2^m < 2^D)
    (lim : ∀ x y z, |E x y z| ≤ 2^m)
    (blind : ∀ i : Fin D, 2*traceOn S E i.castSucc - traceOn S E i.succ = 0) :
    traceOn S E 0 = 0 := by
  apply short_chain _ blind
  unfold traceOn
  apply lt_of_le_of_lt _ small
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => lim x _ _)).trans
  simp




/-- Two simultaneous output sign changes recover a whole lane in two
summands. The condition says the selected shifts have order-two difference. -/
theorem two_sites (i j : Fin (D+1)) (ne : i ≠ j)
    (ord : (S.a j - S.a i) + (S.a j - S.a i) = 0) :
    ∃ f g : G → ℚ, (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ y, g y = 1 ∨ g y = -1) ∧
      ∀ x y z, (2*lane S i x y z - lane S j x y z) +
        f x*g y*(2*lane S i x y z - lane S j x y z) = 4*lane S i x y z := by
  let h := S.a j - S.a i
  have nz : h ≠ 0 := sub_ne_zero.mpr (S.ha.ne ne.symm)
  let e := Fintype.equivFin G
  let f : G → ℚ := fun x => if e x < e (x+h) then 1 else -1
  have sq (x) : f x*f x = 1 := by unfold f; split <;> norm_num
  have flip (x) : f x*f (x+h) = -1 := by
    have nc : e x ≠ e (x+h) := e.injective.ne (by simpa [eq_comm] using nz)
    have back : x+h+h = x := by rw [add_assoc,show h+h = 0 from ord,add_zero]
    unfold f
    rw [back]
    rcases lt_or_gt_of_ne nc with lt|gt
    · simp [lt,lt.not_gt]
    simp [gt,gt.not_gt]
  have sign (x) : f x = 1 ∨ f x = -1 := by unfold f; split <;> simp
  refine ⟨f,fun y => f (y-S.a i),sign,fun y => sign _,fun x y z => ?_⟩
  dsimp only
  by_cases hi : y = x+S.a i
  · have hj : y ≠ x+S.a j := by rw [hi]; exact (add_right_injective x).ne (S.ha.ne ne)
    rw [show lane S j x y z = 0 by simp [lane,hj],hi,add_sub_cancel_right,sq x]
    ring
  rw [show lane S i x y z = 0 by simp [lane,hi]]
  by_cases hj : y = x+S.a j
  · rw [hj,show x+S.a j-S.a i = x+h by unfold h; abel,flip]
    ring
  simp [lane,hj]

end
end Eto.Rows

#print axioms Eto.Rows.mixed_impossible
#print axioms Eto.Rows.chain_blind

#print axioms Eto.Rows.two_sites
