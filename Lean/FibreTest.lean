import FibreIntegers

/-! Different moduli can use different maps, catalogues, and real algebraic integers. -/
namespace Eto.Fibres
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

def Covers (u : Entry J → ℤ) (q r : ℕ) (V : D → Entry K → ℤ) (R : ℤ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (M : C → Maps K (Block J q)) (f : D → C → ℝ),
    Fintype.card C ≤ r ∧ ∀ j x, Close R (V j x) (∑ w, f j w * pull (M w) (power u q) x)

def Shared (t : Entry I → ℤ) (u : Entry J → ℤ) (q r k l : ℕ) : Prop :=
  ∃ (K : P → Type) (_ : ∀ p, Fintype (K p)) (D : Type) (_ : Fintype D)
      (V : D → Entry K → ℤ) (a : D → ℝ) (N : Maps (Block I q) K)
      (H : Type) (_ : Fintype H) (R : H → ℤ),
    (∀ j x, |V j x| ≤ 2^k) ∧
    power t q = pull N (fun x => ∑ j, a j * (V j x:ℝ)) ∧
    Pairwise (fun i j => IsCoprime (R i) (R j)) ∧ 2^l ≤ ∏ i, R i ∧
    ∀ i, Covers u q r V (R i)

def Across (t : Entry I → ℤ) (u : Entry J → ℤ) : Prop :=
  ∀ r L : ℕ, 0 < r → ∀ᶠ q : ℕ in atTop, ∃ k, Shared t u q (2^(q/r)) k (L*(q+k))

variable {g : GroupAt P d → ℤ}

theorem cover_dvd [∀ p, Fintype (K p)] {V : D → Entry K → ℤ}
    (hu : ∃ x, u x ≠ 0) (h : Blind u q r m g) (lift : Covers u q r V R)
    (j : Fin d → D) (x : Fin d → Entry K) :
    R^(m+1) ∣ (∑ σ, g σ * ∏ i, V (j i) (rep σ x i)) := by
  obtain ⟨C,fC,M,f,hc,rel⟩ := lift
  let Y (i : Fin d) (z : Entry K) := ∑ w, f (j i) w * pull (M w) (power u q) z
  let y (σ : GroupAt P d) (i : Fin d) := Y i (rep σ x i)
  apply weighted _ _ y (fun σ i => rel (j i) (rep σ x i))
  intro S hs
  exact mixed_vanish (supported hu q) h M hc (fun i => f (j i))
    (fun i z => (V (j i) z : ℝ) - Y i z) S hs x

theorem joint_dvd [∀ p, Fintype (K p)] {V : D → Entry K → ℤ} [Fintype H]
    (hu : ∃ x, u x ≠ 0) (h : Blind u q r m g)
    (R : H → ℤ) (cop : Pairwise (fun i j => IsCoprime (R i) (R j)))
    (lift : ∀ i, Covers u q r V (R i)) (j : Fin d → D) (x : Fin d → Entry K) :
    (∏ i, R i)^(m+1) ∣ (∑ σ, g σ * ∏ i, V (j i) (rep σ x i)) := by
  rw [← prod_pow]
  exact prod_dvd_of_coprime (fun i _ i' _ ne => (cop ne).pow)
    (fun i _ => cover_dvd hu h (lift i) j x)

theorem shared_test (hu : ∃ x, u x ≠ 0) (hv : Shared t u q r k l) (h : Blind u q r m g)
    (hb : Fintype.card (GroupAt P d) ≤ 2^b) (hc : ∀ s, |g s| ≤ 2^c)
    (gap : d + b + c + (k+1)*d < l*(m+1)) : test (power t q) g := by
  obtain ⟨K,fK,D,fD,V,a,N,H,fH,R,ht,dec,cop,size,lift⟩ := hv
  rw [dec]
  apply test_pull _ N
  apply test_combo
  intro j x
  let v := fun (σ : GroupAt P d) (i : Fin d) => V (j i) (rep σ x i)
  have van : (∑ σ, g σ * ∏ i, v σ i) = 0 := by
    apply small_multiple (joint_dvd hu h R cop lift j x)
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have bound (s : GroupAt P d) : |g s * ∏ i, v s i| ≤ 2^c * 2^(k*d) := by
      rw [abs_mul,abs_prod]
      apply mul_le_mul (hc s) _ (by positivity) (by positivity)
      apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ht (j i) _)).trans
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
    apply (sum_le_sum (fun s _ => bound s)).trans_lt
    rw [sum_const,nsmul_eq_mul,card_univ]
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hb : (Fintype.card (GroupAt P d):ℤ) ≤ 2^b)
      (by positivity : 0 ≤ (2:ℤ)^c * 2^(k*d))).trans_lt
    rw [← pow_add,← pow_add]
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) size _)
    rw [← pow_mul]
    apply pow_lt_pow_right₀ (by norm_num)
    rw [add_mul,one_mul] at gap
    omega
  change (∑ σ, (g σ : ℝ) * ∏ i, (v σ i : ℝ)) = 0
  exact_mod_cast van

end
end Eto.Fibres
