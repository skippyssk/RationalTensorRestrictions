import Choices
import ModOrder

/-! Batching a congruence raises its modulus to a power. -/
namespace Eto.Lift
open PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {C D : Type} {q a e k m h : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]

theorem truncated_mod (v : Fin m → ℤ) (y : Fin m → ℝ)
    (rel : ∀ i, Residue k R (v i) (y i)) (h : ℕ) :
    ∃ c : ℤ, (∏ i, (v i:ℝ)) -
      (∑ S ∈ smallSets m h, ∏ i, if i ∈ S then (v i:ℝ) - y i else y i) =
        ((R^(h+1):ℤ):ℝ)*c := by
  choose z hz using fun i => (rel i).2
  let B := (univ : Finset (Fin m)).powerset
  let G := B.filter (fun S => ¬ S.card ≤ h)
  have eq : (∏ i, v i) = (∑ S ∈ smallSets m h, intMix R v z S) +
        ∑ S ∈ G, intMix R v z S := by
    rw [int_expand R v z]
    exact (sum_filter_add_sum_filter_not B _ _).symm
  have div : R^(h+1) ∣ (∑ S ∈ G, intMix R v z S) :=
    dvd_sum fun S hs => mix_dvd _ _ _ _ (lt_of_not_ge (mem_filter.mp hs).2)
  obtain ⟨c,ec⟩ := div
  refine ⟨c,?_⟩
  have e : (∏ i, v i) - (∑ S ∈ smallSets m h, intMix R v z S) = R^(h+1)*c := by
    rw [eq,ec,add_sub_cancel_left]
  have g := congrArg (fun n : ℤ => (n:ℝ)) e
  simp only [Int.cast_sub,Int.cast_prod,Int.cast_sum,Int.cast_mul,mix_cast v z y hz] at g
  exact g

def FiniteCongruence (t : Entry I → ℤ) (u : Entry J → ℤ) (q a e k : ℕ) (R : ℤ) : Prop :=
  ∃ (K : P → Type) (_ : ∀ p,Fintype (K p))
    (C D : Type) (_ : Fintype C) (_ : Fintype D)
    (M : C → Maps K (Block J q)) (V : D → Entry K → ℤ) (f : D → C → ℝ)
    (b : D → ℝ) (N : Maps (Block I q) K),
    Fintype.card C ≤ 2^a ∧ Fintype.card (Entry K) ≤ 2^e ∧
    (∀ j x, Residue k R (V j x) (∑ w, f j w * pull (M w) (power u q) x)) ∧
    power t q = pull N (fun x => ∑ j, b j * (V j x : ℝ))

variable {t : Entry I → ℤ} {u : Entry J → ℤ}

theorem mod_supply (hr : 2^k < R) (lift : FiniteCongruence t u q a e k R) (ht : ∃ x, t x ≠ 0) :
    ∃ y, power u q y ≠ 0 := by
  obtain ⟨K,fK,C,D,fC,fD,M,V,f,b,N,_,_,rel,dec⟩ := lift
  by_contra! nz
  have eq (w z) : V w z = 0 := by
    have h := rel w z
    simp only [pull,nz,zero_mul,sum_const_zero,mul_zero] at h
    exact residue_zero h hr
  obtain ⟨x,hx⟩ := supported ht q
  apply hx
  rw [dec]
  simp [pull,eq]

set_option maxHeartbeats 650000 in
theorem batch_congruence (hr : 2^k < R) (m h : ℕ) (lift : FiniteCongruence t u q a e k R) (ht : ∃ x, t x ≠ 0)
    :
    Via t u (m*q) (2^(m+a*m+e*h)) (Residue (k*m) (R^(h+1))) := by
  obtain ⟨y,hy⟩ := mod_supply hr lift ht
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
    change ∃ c : ℤ, (∏ i, (V (j i) (z i) : ℝ)) -
      ∑ w : Code C (Entry K) m h, ∏ i, A i (word w i) = ((R^(h+1):ℤ) : ℝ)*c
    rw [code_sum]
    simp only [small,big]
    exact truncated_mod (fun i => V (j i) (z i)) (fun i => Y (j i) (z i))
      (fun i => rel (j i) (z i)) h

end
end Eto.Lift
