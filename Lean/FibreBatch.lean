import FibreOrder

/-! Replicate a one-block congruence and pay only for sparse errors. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def target (t : Entry I → ℤ) (q : ℕ) (_ : Unit) (x : Entry (Block I q)) : ℤ :=
  tpow t q ((pack I q).symm x)

def Direct (t : Entry I → ℤ) (u : Entry J → ℤ) (q r : ℕ) (R : ℤ) : Prop :=
  Covers u q r (target t q) R

variable [∀ p, Fintype (I p)] {a e h n : ℕ}

def flatten (M : Maps (Block (Block I q) m) (Block J (m*q))) :
    Maps (Block I (m*q)) (Block J (m*q)) :=
  fun p x => M p (fun i j => x (finProdFinEquiv (i,j)))

omit [∀ p,Fintype (I p)] in
theorem flat_pull (M : Fin m → Maps (Block I q) (Block J q))
    (x : Entry (Block I (m*q))) :
    pull (flatten (together M)) (power u (m*q)) x =
      ∏ i, pull (M i) (power u q) (chunks I m q x i) := by
  exact pull_chunks u M (fun p i j => x p (finProdFinEquiv (i,j)))

set_option maxHeartbeats 750000 in
theorem batch_direct (hu : ∃ x, u x ≠ 0) (m h : ℕ) (lift : Direct t u q (2^a) R) :
    Direct t u (m*q) (2^(m+a*m+Fintype.card (Entry I)*q*h)) (R^(h+1)) := by
  obtain ⟨y,hy⟩ := supported hu q
  obtain ⟨C,fC,M,f,hc,rel⟩ := lift
  let K := Block I q
  let Y (x : Entry K) := ∑ w, f () w * pull (M w) (power u q) x
  let E (x : Entry K) := power t q x - Y x
  let G : C ⊕ Entry K → Maps K (Block J q) := Sum.elim M (fun x => spike x y)
  let F : C ⊕ Entry K → ℝ := Sum.elim (f ()) (fun x => E x / power u q y)
  refine ⟨Code C (Entry K) m h,inferInstance,
    fun w => flatten (together (fun i => G (Lift.word w i))),
    fun _ w => ∏ i, F (Lift.word w i),code_card hc (pad_size I q) m h,?_⟩
  intro _ x
  let z := chunks I m q x
  let A (i : Fin m) (w : C ⊕ Entry K) := F w * pull (G w) (power u q) (z i)
  have small (i) : (∑ w : C, A i (.inl w)) = Y (z i) := rfl
  have big (i) : (∑ w : Entry K, A i (.inr w)) = E (z i) := spike_sum hy E (z i)
  simp only [flat_pull,← prod_mul_distrib]
  change Close (R^(h+1)) (power t (m*q) x)
    (∑ w : Code C (Entry K) m h, ∏ i, A i (Lift.word w i))
  rw [power_chunks,code_sum]
  simp only [small,big]
  exact truncate (fun i => target t q () (z i)) (fun i => Y (z i))
    (fun i => rel () (z i)) h

omit [∀ p,Fintype (I p)] in
theorem short_cover {r' : ℕ} (h : Direct t u (n+b) r R)
    (le : r * Fintype.card (Entry (Block J b)) ≤ r') :
    Covers u n r' (target t (n+b)) R := by
  obtain ⟨C,fC,M,f,cnt,rel⟩ := h
  refine ⟨C × Entry (Block J b),inferInstance,fun w => fixInput (n := n) (M w.1) w.2,
    fun i w => f i w.1 * power u b w.2,?_,?_⟩
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ cnt).trans le
  intro j x
  rw [Fintype.sum_prod_type]
  have e := rel j x
  simp only [pull_join (n := n),mul_sum,← mul_assoc] at e
  exact e

theorem shared_from_direct (ht : ∃ x, t x ≠ 0) {r' : ℕ} [Fintype H]
    (R : H → ℤ) (cop : Pairwise (fun i j => IsCoprime (R i) (R j)))
    (sz : 2^l ≤ ∏ i, R i) (lift : ∀ i, Direct t u (n+b) r (R i))
    (height : ∀ x, |target t (n+b) () x| ≤ 2^k)
    (le : r * Fintype.card (Entry (Block J b)) ≤ r') :
    Shared t u n r' k l := by
  obtain ⟨z,hz⟩ := supported ht b
  refine ⟨Block I (n+b),inferInstance,Unit,inferInstance,target t (n+b),
    fun _ => (power t b z)⁻¹,fun p x y => idMap (Block I (n+b)) p (Fin.append x (z p)) y,
    H,inferInstance,R,fun _ => height,?_,cop,sz,fun i => short_cover (lift i) le⟩
  funext x
  change power t n x = pull (idMap (Block I (n+b)))
    (fun y => ∑ j, (power t b z)⁻¹ * (target t (n+b) j y:ℝ)) (join I n b (x,z))
  rw [pull_id]
  simp only [Fintype.sum_unique]
  change power t n x = (power t b z)⁻¹ * power t (n+b) (join I n b (x,z))
  rw [power_join,mul_left_comm,inv_mul_cancel₀ hz,mul_one]

end
end Eto.Fibres
