import FibreBatch

/-! A finite family of lengths can be aligned using a common multiple Q. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def Menu (t : Entry I → ℤ) (u : Entry J → ℤ) (s L Q : ℕ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (R : H → ℤ) (a q f : H → ℕ),
    Pairwise (fun i j => IsCoprime (R i) (R j)) ∧
    2^(L*Q) ≤ ∏ i, R i ^ f i ∧
    ∀ i, 1 ≤ R i ∧ f i * q i = Q ∧ s * (a i + 1) ≤ q i ∧
      Direct t u (q i) (2^(a i)) (R i)

def Accumulating (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s L : ℕ, 0 < s → ∃ Q : ℕ, 0 < Q ∧ Menu t u s L Q

def Uniform (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ Q : ℕ, 0 < Q ∧ ∀ L : ℕ, Menu t u s L Q

variable {a f n h Q z s L : ℕ}

theorem powers [Fintype H] (R : H → ℤ) (f : H → ℕ) (m : ℕ)
    (pos : ∀ i, 1 ≤ R i) (sz : 2^l ≤ ∏ i, R i ^ f i) :
    2^(l*m) ≤ ∏ i, R i ^ (m*f i + 1) := by
  rw [pow_mul]
  apply (pow_le_pow_left₀ (by positivity) sz _).trans
  rw [← prod_pow]
  apply prod_le_prod₀
  · intro i _
    exact pow_nonneg (pow_nonneg (by have := pos i; omega) _) _
  intro i _
  rw [← pow_mul, mul_comm (f i)]
  exact pow_le_pow_right₀ (pos i) (by omega)

theorem ceiling_price (hr : 0 < r) (hc : 8*r*(a+1) ≤ q) (he : 8*r*h ≤ z)
    (eq : f*q = Q) :
    m*z*f + a*(m*z*f) + h*q*(m*f) ≤ m*(z*Q)/(4*r) := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*r)).mpr
  have h1 : (m*z*f+a*(m*z*f))*(8*r) ≤ m*(z*Q) := by
    rw [← eq]
    calc
      _ = 8*r*(a+1)*(m*z*f) := by ring
      _ ≤ q*(m*z*f) := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have h2 : h*q*(m*f)*(8*r) ≤ m*(z*Q) := by
    rw [← eq]
    calc
      _ = 8*r*h*(q*m*f) := by ring
      _ ≤ z*(q*m*f) := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  nlinarith

omit [Fintype P] [DecidableEq P] in
theorem height_target (ht : ∀ x, |t x| ≤ 2^k) (n : ℕ) (x : Entry (Block I n)) :
    |target t n () x| ≤ 2^(k*n) := by
  unfold target
  rw [tpow_apply, abs_prod]
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ht _)).trans
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]

variable [∀ p, Fintype (I p)]

theorem raise_direct (hu : ∃ x, u x ≠ 0) (hr : 0 < r) (hc : 8*r*(a+1) ≤ q)
    (hz : 8*r*Fintype.card (Entry I) ≤ z) (eq : f*q = Q)
    (lift : Direct t u q (2^a) R) (m : ℕ) :
    Direct t u (m*(z*Q)) (2^(m*(z*Q)/(4*r))) (R^(m*f+1)) := by
  have use := batch_direct hu (m*z*f) (m*f) lift
  rw [mul_assoc (m*z), eq, mul_assoc m] at use
  obtain ⟨C,fC,M,g,hg,rel⟩ := use
  exact ⟨C,fC,M,g,hg.trans (Nat.pow_le_pow_right (by decide) (ceiling_price hr hc hz eq)),rel⟩

theorem from_menu (ht : ∃ x, t x ≠ 0) (hu : ∃ x, u x ≠ 0)
    (cap : ∀ x, |t x| ≤ 2^k) (hr : 0 < r) (hQ : 0 < Q) (pz : 0 < z)
    (hz : 8*r*Fintype.card (Entry I) ≤ z)
    (h : Menu t u (8*r) (L*(1+k)*z) Q)
    (large : z*Q+2*r*Fintype.card (Entry J)*(z*Q) ≤ n) :
    ∃ k', Shared t u n (2^(n/r)) k' (L*(n+k')) := by
  obtain ⟨H,fH,R,a,q,f,cop,sz,each⟩ := h
  obtain ⟨m,b,eq,hb⟩ := rounding (by positivity : 0 < z*Q) n
  let A := (n+b)/(4*r)
  have cost : 8*r*A ≤ 2*(n+b) := by
    have e : 4*r*A ≤ n+b := Nat.mul_div_le _ _
    linarith
  have limit : L*(n+k*(n+b)) ≤ L*(1+k)*z*Q*m := by
    apply le_trans (Nat.mul_le_mul_left L
      (Nat.add_le_add_right (Nat.le_add_right n b) (k*(n+b))) : L*(n+k*(n+b)) ≤ L*((n+b)+k*(n+b)))
    rw [eq]
    exact le_of_eq (by ring)
  refine ⟨k*(n+b),shared_from_direct (n := n) (b := b) (r := 2^A) ht
    (fun i => R i ^ (m*f i+1)) (fun _ _ ne => (cop ne).pow)
    ((pow_le_pow_right₀ (by norm_num) limit).trans (powers R f m (fun i => (each i).1) sz))
    ?_ (height_target cap _) ?_⟩
  · intro i
    obtain ⟨_,he,hc,lift⟩ := each i
    unfold A
    rw [eq]
    exact raise_direct hu hr hc hz he lift m
  · apply (Nat.mul_le_mul_left _ (pad_size J b)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (final_price hr cost hb large)

end
end Eto.Fibres
