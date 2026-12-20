import LiftOrder

/-! Batching exact site actions without restrictions on their coefficients. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {D C : Type} {m q b n r k l : ℕ}

def chunks (J : P → Type) (m q : ℕ) :
    Entry (Block J (m*q)) ≃ (Fin m → Entry (Block J q)) where
  toFun y i p a := y p (finProdFinEquiv (i,a))
  invFun x p a := x (finProdFinEquiv.symm a).1 p (finProdFinEquiv.symm a).2
  left_inv := by
    intro x
    funext p a
    change x p (finProdFinEquiv (finProdFinEquiv.symm a)) = _
    rw [Equiv.apply_symm_apply]
  right_inv := by intro x; funext i p a; simp

def swap (K : P → Type) (m : ℕ) : Entry (Block K m) ≃ (Fin m → Entry K) :=
  (pack K m).symm

def together (M : Fin m → Maps K (Block J q)) : Maps (Block K m) (Block J (m*q)) :=
  fun p i j => ∏ a, M a p (i a) (fun b => j (finProdFinEquiv (a,b)))

def decodeBlocks (N : Maps (Block I q) K) (m : ℕ) : Maps (Block I (m*q)) (Block K m) :=
  fun p i j => ∏ a, N p (fun b => i (finProdFinEquiv (a,b))) (j a)

theorem power_chunks (u : Entry J → ℤ) (y : Entry (Block J (m*q))) :
    power u (m*q) y = ∏ i, power u q (chunks J m q y i) := by
  simp only [power,tpow_apply,Int.cast_prod]
  rw [← Equiv.prod_comp (finProdFinEquiv (m := m) (n := q)), Fintype.prod_prod_type]
  rfl

variable [Fintype P] [DecidableEq P]

theorem pull_chunks [∀ p,Fintype (J p)] (u : Entry J → ℤ) (M : Fin m → Maps K (Block J q))
    (x : Entry (Block K m)) :
    pull (together M) (power u (m*q)) x =
      ∏ i, pull (M i) (power u q) (swap K m x i) := by
  unfold pull
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (chunks J m q) _ _ fun y => ?_
  rw [prod_mul_distrib,power_chunks]
  unfold together
  rw [prod_comm (s := (univ : Finset P)) (t := (univ : Finset (Fin m)))]
  rfl

theorem decode_chunks [∀ p,Fintype (K p)] (N : Maps (Block I q) K) (v : Entry K → ℝ)
    (x : Entry (Block I (m*q))) :
    pull (decodeBlocks N m) (fun y => ∏ i, v (swap K m y i)) x =
      ∏ i, pull N v (chunks I m q x i) := by
  unfold pull
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (swap K m) _ _ fun y => ?_
  rw [prod_mul_distrib]
  unfold decodeBlocks
  rw [prod_comm (s := (univ : Finset P)) (t := (univ : Finset (Fin m)))]
  rfl

def batchV (V : D → Entry K → ℤ) (j : Fin m → D) (x : Entry (Block K m)) : ℤ :=
  ∏ i, V (j i) (swap K m x i)

theorem batch_decode [∀ p,Fintype (K p)] [Fintype D] {t : Entry I → ℤ}
    (V : D → Entry K → ℤ) (a : D → ℝ) (N : Maps (Block I q) K)
    (dec : power t q = pull N (fun x => ∑ j, a j * (V j x : ℝ))) (m : ℕ) :
    power t (m*q) = pull (decodeBlocks N m)
      (fun x => ∑ j, (∏ i, a (j i)) * (batchV V j x : ℝ)) := by
  funext x
  rw [power_chunks,dec,← decode_chunks]
  simp only [Fintype.prod_sum,prod_mul_distrib,batchV,Int.cast_prod]

def join (J : P → Type) (n b : ℕ) :
    Entry (Block J n) × Entry (Block J b) ≃ Entry (Block J (n+b)) where
  toFun z p := Fin.append (z.1 p) (z.2 p)
  invFun z := (fun p i => z p (i.castAdd b),fun p i => z p (i.natAdd n))
  left_inv := by intro x; ext p i <;> simp
  right_inv := by
    intro z
    funext p i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp

omit [Fintype P] [DecidableEq P] in
theorem power_join (u : Entry J → ℤ) (x : Entry (Block J n)) (y : Entry (Block J b)) :
    power u (n+b) (join J n b (x,y)) = power u n x * power u b y := by
  simp [power,Fin.prod_univ_add,pack,join]

def fixInput (M : Maps K (Block J (n+b))) (z : Entry (Block J b)) : Maps K (Block J n) :=
  fun p x y => M p x (Fin.append y (z p))

theorem pull_join [∀ p,Fintype (J p)] (u : Entry J → ℤ)
    (M : Maps K (Block J (n+b))) (x : Entry K) :
    pull M (power u (n+b)) x =
      ∑ z, power u b z * pull (fixInput M z) (power u n) x := by
  unfold pull
  rw [← Equiv.sum_comp (join J n b),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [power_join,mul_comm (power u n _),mul_assoc]
  rfl

omit [Fintype P] [DecidableEq P] in
theorem supported {t : Entry I → ℤ} (ht : ∃ x, t x ≠ 0) (b : ℕ) :
    ∃ y, power t b y ≠ 0 := by
  obtain ⟨x,hx⟩ := ht
  refine ⟨fun p _ => x p,?_⟩
  simp [power,pack,hx]

theorem shorten [∀ p,Fintype (J p)] {t : Entry I → ℤ} {u : Entry J → ℤ}
    {rel : ℤ → ℝ → Prop} {r' : ℕ} (ht : ∃ x, t x ≠ 0)
    (h : Via t u (n+b) r rel) (le : r * Fintype.card (Entry (Block J b)) ≤ r') :
    Via t u n r' rel := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,a,N,cnt,close,dec⟩ := h
  obtain ⟨z,hz⟩ := supported ht b
  refine ⟨K,fK,C × Entry (Block J b),D,inferInstance,fD,
    fun w => fixInput (n := n) (M w.1) w.2,V,
    fun i w => f i w.1 * power u b w.2,fun i => (power t b z)⁻¹ * a i,
    fun p x y => N p (Fin.append x (z p)) y,?_,?_,?_⟩
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ cnt).trans le
  · intro j x
    rw [Fintype.sum_prod_type]
    have e := close j x
    simp only [pull_join (n := n),mul_sum,← mul_assoc] at e
    exact e
  · funext x
    have e := congrFun dec (join I n b (x,z))
    rw [power_join] at e
    unfold pull at *
    simp only [mul_assoc,← mul_sum]
    change power t n x = (power t b z)⁻¹ * (∑ y, (∑ j, a j * (V j y : ℝ)) *
      ∏ p, N p (join I n b (x,z) p) (y p))
    rw [← e,mul_left_comm,inv_mul_cancel₀ hz,mul_one]

end
end Eto.Lift
