import Choices

/-! A single finite input to the batching argument. Only the format,
catalogue length and height of the integer points enter the estimates. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {C D : Type} {q a e k l m h l' : ℕ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

def FiniteLift (t : Entry I → ℤ) (u : Entry J → ℤ) (q a e k l : ℕ) : Prop :=
  ∃ (K : P → Type) (_ : ∀ p,Fintype (K p))
    (C D : Type) (_ : Fintype C) (_ : Fintype D)
    (M : C → Maps K (Block J q)) (V : D → Entry K → ℤ) (f : D → C → ℝ)
    (b : D → ℝ) (N : Maps (Block I q) K),
    Fintype.card C ≤ 2^a ∧ Fintype.card (Entry K) ≤ 2^e ∧
    (∀ j x, Precise k l (V j x) (∑ w, f j w * pull (M w) (power u q) x)) ∧
    power t q = pull N (fun x => ∑ j, b j * (V j x : ℝ))

variable {t : Entry I → ℤ} {u : Entry J → ℤ}

theorem supply_nonzero (lift : FiniteLift t u q a e k l) (ht : ∃ x, t x ≠ 0) :
    ∃ y, power u q y ≠ 0 := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,b,N,_,_,rel,dec⟩ := lift
  by_contra! nz
  have eq (w z) : V w z = 0 := by
    have error := (rel w z).2.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    simp only [pull,nz,zero_mul,sum_const_zero,mul_zero,sub_zero] at error
    have bound : |V w z| < 1 := by exact_mod_cast error
    rw [abs_lt] at bound
    omega
  obtain ⟨x,hx⟩ := supported ht q
  apply hx
  rw [dec]
  simp [pull,eq]

set_option maxHeartbeats 650000 in
theorem batch (lift : FiniteLift t u q a e k l) (ht : ∃ x, t x ≠ 0)
    (gap : m + (k+1)*m + l' < l*(h+1)) :
    Via t u (m*q) (2^(m+a*m+e*h)) (Precise (k*m) l') := by
  obtain ⟨y,hy⟩ := supply_nonzero lift ht
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,b,N,hc,he,rel,dec⟩ := lift
  let Y (i : D) (x : Entry K) := ∑ w, f i w * pull (M w) (power u q) x
  let E (i : D) (x : Entry K) := (V i x : ℝ) - Y i x
  let G : C ⊕ Entry K → Maps K (Block J q) := Sum.elim M (fun x => spike x y)
  let F (j : D) : C ⊕ Entry K → ℝ := Sum.elim (f j) (fun x => E j x / power u q y)
  refine ⟨Block K m,inferInstance,Code C (Entry K) m h,Fin m → D,inferInstance,
    inferInstance,fun w => together (fun i => G (word w i)),batchV V,
    fun j w => ∏ i, F (j i) (word w i),fun j => ∏ i, b (j i),decodeBlocks N m,
    code_card hc he m h,?_,batch_decode V b N dec m⟩
  intro j x
  let z := swap K m x
  have hv (i) := (rel (j i) (z i)).1
  constructor
  · unfold batchV
    rw [abs_prod]
    apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hv i)).trans
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
  · let A (i : Fin m) (w : C ⊕ Entry K) :=
      F (j i) w * pull (G w) (power u q) (z i)
    have small (i) : (∑ w : C, A i (.inl w)) = Y (j i) (z i) := rfl
    have big (i) : (∑ w : Entry K, A i (.inr w)) = E (j i) (z i) :=
      spike_sum hy (E (j i)) (z i)
    simp only [pull_chunks,← prod_mul_distrib, batchV, Int.cast_prod]
    change |(∏ i, (V (j i) (z i) : ℝ)) -
      ∑ w : Code C (Entry K) m h, ∏ i, A i (word w i)| < _
    rw [code_sum]
    simp only [small,big]
    exact truncated_error (fun i => V (j i) (z i)) (fun i => Y (j i) (z i))
      hv (fun i => (rel (j i) (z i)).2.le) gap

end
end Eto.Lift
