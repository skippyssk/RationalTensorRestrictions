import PairExact

/-! # A single good exact power per requested rate

Product maps concatenate at the physical sites. An incomplete block is
handled by sending a supported input to each output separately. The case
of zero demand needs no supported input.
-/

namespace Eto
open Filter
variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ p,Fintype (J p)]
    {x : (∀ p,I p) → ℚ} {y : (∀ p,J p) → ℚ}

def ExactAt (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) (n : ℕ) (C : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : W → KMatrix ℚ I J n),
    (Fintype.card W : ℝ) ≤ C ∧
    ∀ a : Words I n, (∏ i, x (a i)) = ∑ j, ∑ s : Words J n,
      (∏ p, M j p (fun i => a i p) (fun i => s i p)) * ∏ i, y (s i)

namespace ExactAt
variable {n m : ℕ} {C D : ℝ}

theorem zero (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ) : ExactAt x y 0 1 := by
  refine ⟨Unit,inferInstance,fun _ _ _ _ => 1,by simp,?_⟩
  intro a
  simp [Words]

theorem mono (h : ExactAt x y n C) (le : C ≤ D) : ExactAt x y n D := by
  obtain ⟨W,fW,M,cnt,eq⟩ := h
  exact ⟨W,fW,M,cnt.trans le,eq⟩

theorem add (h : ExactAt x y n C) (g : ExactAt x y m D) :
    ExactAt x y (n+m) (C*D) := by
  obtain ⟨W,fW,M,cnt,eq⟩ := h
  obtain ⟨V,fV,N,cnt',eq'⟩ := g
  let L : W × V → KMatrix ℚ I J (n+m) := fun s p a b =>
    M s.1 p (fun i => a (i.castAdd m)) (fun i => b (i.castAdd m)) *
    N s.2 p (fun i => a (i.natAdd n)) (fun i => b (i.natAdd n))
  refine ⟨W × V,inferInstance,L,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul cnt cnt' (by positivity) ((Nat.cast_nonneg _).trans cnt)
  intro a
  rw [Fin.prod_univ_add, eq (fun i => a (i.castAdd m)), eq' (fun i => a (i.natAdd n)),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := ∀ p, J p) n m),Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_add]
  simp only [L, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right,
    Finset.prod_mul_distrib]
  ring

theorem blocks (h : ExactAt x y n C) (m : ℕ) : ExactAt x y (n*m) (C^m) := by
  induction m with
  | zero => simpa using zero x y
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact ih.add h

theorem supported (h : ExactAt x y n C) (hn : 0 < n) (hx : ∃ a, x a ≠ 0) :
    ∃ b, y b ≠ 0 := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨W,fW,M,_,eq⟩ := h
  by_contra! hz
  have h0 (s : Words J n) : ∏ i, y (s i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0,hn⟩ : Fin n)) (hz _)
  have e := eq (fun _ => a)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,h0,mul_zero,
    Finset.sum_const_zero] at e
  exact pow_ne_zero n ha e

variable [Nonempty P] [∀ p,Fintype (I p)]

theorem letter (x : (∀ p,I p) → ℚ) (hy : ∃ b, y b ≠ 0) :
    ExactAt x y 1 (Fintype.card (∀ p,I p) + 1) := by
  classical
  obtain ⟨b,hb⟩ := hy
  let p₀ : P := Classical.arbitrary _
  let M : (∀ p,I p) → KMatrix ℚ I J 1 := fun a p i j =>
    if i 0 = a p then if j 0 = b p then if p = p₀ then x a / y b else 1 else 0 else 0
  refine ⟨_,inferInstance,M,by simp,?_⟩
  intro a
  rw [Fintype.sum_eq_single (a 0)]
  · rw [Fintype.sum_eq_single (fun _ => b)]
    · simp [M, hb]
    · intro s hs
      have ne : s 0 ≠ b := by
        intro e
        apply hs
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact e
      obtain ⟨p,hp⟩ := Function.ne_iff.mp ne
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [M,hp]),zero_mul]
  · intro v hv
    obtain ⟨p,hp⟩ := Function.ne_iff.mp (Ne.symm hv)
    apply Finset.sum_eq_zero
    intro s _
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [M,hp]),zero_mul]

end ExactAt

/-- Arbitrarily cheap positive powers suffice, with no restriction on how
far apart the witnessing lengths are. All sites retain distinct local maps. -/
theorem exact_iff_single [Nonempty P] [∀ p,Fintype (I p)] :
    ExactRestriction x y ↔ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ExactAt x y n (Real.exp (ε*n)) := by
  constructor
  · intro h ε he
    exact ((eventually_gt_atTop 0).and (h ε he)).exists
  intro h ε he
  by_cases hx : ∃ a, x a ≠ 0
  · obtain ⟨q,hq,good⟩ := h (ε/2) (half_pos he)
    have one := ExactAt.letter x (good.supported hq hx)
    let D : ℝ := Fintype.card (∀ p,I p) + 1
    have d1 : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
    obtain ⟨k,hk⟩ := exists_nat_gt (D^q / (ε/2))
    filter_upwards [eventually_ge_atTop k] with n hn
    have rem : D^(n%q) ≤ Real.exp (ε/2*n) := by
      calc
        _ ≤ D^q := pow_le_pow_right₀ d1 (Nat.mod_lt n hq).le
        _ ≤ ε/2 * n := by
          rw [mul_comm]
          exact (div_le_iff₀ (half_pos he)).mp (hk.le.trans (Nat.cast_le.mpr hn))
        _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have bulk : Real.exp (ε/2*q) ^ (n/q) ≤ Real.exp (ε/2*n) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have bound : (q:ℝ) * (n/q : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n q
      calc
        _ = ε/2 * (q * ((n/q : ℕ) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left bound (half_pos he).le
    have built := (good.blocks (n/q)).add (one.blocks (n%q))
    rw [one_mul, Nat.div_add_mod] at built
    apply built.mono
    exact (mul_le_mul bulk rem (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add, ← add_mul, add_halves])
  · push Not at hx
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine ⟨Empty,inferInstance,fun i => i.elim,by simp; positivity,fun a => ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0,hn⟩ : Fin n)) (hx _)]
    simp

end Eto

#print axioms Eto.ExactAt.add
#print axioms Eto.ExactAt.letter
#print axioms Eto.exact_iff_single
