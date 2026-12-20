import Transport

/-! A supported input supplies any suffix. It costs one binary map for
each output suffix, with no change to the coefficient-height budget. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {n b l m : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

def Family (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (n l m : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : W → SiteMatrices I J n),
    Fintype.card W ≤ m ∧
    (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
    ∀ e : Words I n → ℤ, (∀ a, |e a| ≤ (2:ℤ)^l) →
      (∀ w, ∑ a, e a * contract u (M w) a = 0) → ∑ a, e a * tpow t n a = 0

def pad (M : SiteMatrices I J n) (x : Words I b) (y : ∀ p,J p) :
    SiteMatrices I J (n+b) :=
  fun p i j => if ∀ k : Fin b, i (k.natAdd n) = x k p ∧ j (k.natAdd n) = y p
    then M p (fun h => i (h.castAdd b)) (fun h => j (h.castAdd b)) else 0

omit [∀ p,Fintype (I p)] in
theorem pad_value (M : SiteMatrices I J n) (x : Words I b) (y : ∀ p,J p)
    (a : Words I n) (z : Words I b) :
    contract u (pad M x y) (Fin.append a z) =
      if z = x then contract u M a * u y ^ b else 0 := by
  unfold contract
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := ∀ p,J p) n b),Fintype.sum_prod_type]
  have e (c : Words J b) :
      (∀ p, ∀ k : Fin b, z k p = x k p ∧ c k p = y p) ↔ z = x ∧ c = (fun _ => y) := by
    constructor
    · intro h
      exact ⟨funext fun k => funext fun p => (h p k).1,
        funext fun k => funext fun p => (h p k).2⟩
    · rintro ⟨rfl,rfl⟩ p k
      exact ⟨rfl,rfl⟩
  simp only [Fin.appendEquiv_apply,pad,Fin.append_left,Fin.append_right,
    prod_ite_zero,mem_univ,forall_true_left,e]
  by_cases zx : z = x
  · simp only [zx,ite_true,sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single_of_mem (fun _ => y) (mem_univ _)]
    · simp [Fin.prod_univ_add]
      ring
    · intro c _ ne
      simp [ne]
  · simp [zx]

theorem Family.suffix (h : Family t u n l m)
    (hn : 0 < n) (b : ℕ) : Family t u (n+b) l (m*letters I^b) := by
  obtain ⟨W,fw,M,sz,binary,det⟩ := h
  by_cases hu : ∃ y, u y ≠ 0
  · obtain ⟨y,hy⟩ := hu
    refine ⟨W × Words I b, inferInstance,fun k => pad (M k.1) k.2 y,?_,?_,?_⟩
    · rw [Fintype.card_prod]
      simp only [Words,letters,Fintype.card_fun,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ sz
    · intro w p i j
      simp only [pad]
      split
      · exact binary _ _ _ _
      · exact Or.inl rfl
    · intro e he zero
      have z (x : Words I b) : ∑ a : Words I n, e (Fin.append a x) * tpow t n a = 0 := by
        apply det _ (fun a => he _)
        intro w
        suffices eq : (∑ a : Words I n, e (Fin.append a x) * contract u (M w) a) * u y ^ b = 0 from
          (mul_eq_zero.mp eq).resolve_right (pow_ne_zero b hy)
        have g := zero (w,x)
        rw [← Equiv.sum_comp (Fin.appendEquiv (α := ∀ p,I p) n b),Fintype.sum_prod_type] at g
        change (∑ a : Words I n, ∑ z : Words I b,
          e (Fin.append a z) * contract u (pad (M w) x y) (Fin.append a z)) = 0 at g
        simp only [pad_value, mul_ite,mul_zero,
          Fintype.sum_ite_eq', ← mul_assoc,← sum_mul] at g
        exact g
      rw [← Equiv.sum_comp (Fin.appendEquiv (α := ∀ p,I p) n b),Fintype.sum_prod_type,sum_comm]
      apply sum_eq_zero
      intro x _
      have p (a : Words I n) : tpow t (n+b) (Fin.append a x) = tpow t n a * tpow t b x := by
        simp only [tpow_apply,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
      change ∑ a : Words I n, e (Fin.append a x) * tpow t (n+b) (Fin.append a x) = 0
      simp only [p,← mul_assoc,← sum_mul,z,zero_mul]

  · push Not at hu
    have ht (x : ∀ p,I p) : t x = 0 := by
      let a : Words I n := fun _ => x
      let e (z : Words I n) : ℤ := if z = a then 1 else 0
      have h0 (s : Words J n) : ∏ i, u (s i) = 0 :=
        prod_eq_zero (mem_univ (⟨0,hn⟩ : Fin n)) (hu _)
      have eq := det e (by intro z; unfold e; split <;> simp; exact one_le_pow₀ (by norm_num))
        (by intro w; simp only [contract,h0,zero_mul, sum_const_zero,mul_zero])
      have qx : t x ^ n = 0 := by simpa [e,a,tpow_apply] using eq
      by_contra ne
      exact pow_ne_zero n ne qx
    refine ⟨Empty,inferInstance,(fun w : Empty => w.elim),by simp,by intro w; exact w.elim,?_⟩
    intro e _ _
    simp [ht,zero_pow (show n+b ≠ 0 by omega)]

end
end Eto.PermTest
#print axioms Eto.PermTest.Family.suffix
