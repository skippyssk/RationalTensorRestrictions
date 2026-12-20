import RowThreshold

/-! Modular comparison reaches normalized list cost arbitrarily close to one. Strictly below one suffices for ordinary comparison. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section

theorem choose_price (T U C j m : ℕ) :
    ∃ L K n a : ℕ, m ≤ K ∧ C+L ≤ K*n ∧ n+2 ≤ 2^a ∧
      1+j < L ∧ T*(1+(K+U)) ≤ L ∧ T*((K+U)*2^a) < (T+1)*L := by
  let K := T*U+m+1
  let b := C+1+j+T*(1+(K+U)) + 2*T*(K+U)+(T+1)*C
  let a := b+2
  let n := 2^a-2
  have big : b < n := by
    have : b+2 < 2^a := Nat.lt_two_pow_self
    unfold n
    omega
  have eq : n+2 = 2^a := by
    have : b+2 < 2^a := Nat.lt_two_pow_self
    unfold n
    omega
  have pos : n ≤ K*n := Nat.le_mul_of_pos_left _ (by unfold K; omega)
  have low : C+1+j+T*(1+(K+U)) < n := by unfold b at big; omega
  let L := K*n-C
  have same : C + L = K*n := by unfold L; omega
  refine ⟨L,K,n,a,by unfold K; omega,same.le,eq.le,by omega,by omega,?_⟩
  have hi : 2*T*(K+U)+(T+1)*C < n := by unfold b at big; omega
  rw [← eq]
  have add := congrArg ((T+1) * ·) same
  have key : (T*U+1)*n ≤ K*n := Nat.mul_le_mul_right _ (by unfold K; omega)
  nlinarith

variable {P : Type} {I J Z : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]


def Bare (t : Entry I → ℤ) (u : Entry J → ℤ) (p : P) (q r L k a : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (M : C → SiteMatrices I J q),
    Fintype.card C ≤ 2^(q/r) ∧ (∀ w i x y, M w i x y = 0 ∨ M w i x y = 1) ∧
    ∀ (v : out I p q) (R : ℕ), 0 < R → R ≤ 2^(L*q) →
      Recover (supply u M p) (demand t q p v) (k*q) a R

def Boundary (t : Entry I → ℤ) (u : Entry J → ℤ) (p : P) : Prop :=
  ∀ r T : ℕ, 0 < r → ∃ L k a : ℕ, Fibres.bits t u ≤ k ∧
    1 + Fintype.card (J p) < L ∧ T*(1+k) ≤ L ∧ T*(k*2^a) < (T+1)*L ∧
    ∀ᶠ q : ℕ in atTop, Bare t u p q r L k a

theorem tests_of_bare {L : ℕ} (p : P) (h : Bare t u p q r L k a) :
    Tests t u p q r L k a := by
  obtain ⟨C,fC,M,hc,bit,all⟩ := h
  refine ⟨C,fC,M,hc,bit,fun v => ⟨1,one_ne_zero,?_,fun N pos sz => adjust_one (all v N pos sz)⟩⟩
  rw [Int.natAbs_one]
  exact Nat.one_le_pow _ _ (by decide)

theorem boundary_congruent (p : P) (h : Boundary t u p) : Congruent t u := by
  intro r T hr
  obtain ⟨L,k,a,_,_,high,_,all⟩ := h r T hr
  filter_upwards [all] with q hq
  obtain ⟨C,fC,M,hc,_,good⟩ := hq
  let N := 2^(L*q)
  refine ⟨k*q,(N:ℤ),?_,via_of_rows M p hc
    (fun v => ⟨a,good v N (by unfold N; positivity) le_rfl⟩)⟩
  have le : T*(q+k*q) ≤ L*q := by
    rw [show T*(q+k*q) = T*(1+k)*q by ring]
    exact Nat.mul_le_mul_right q high
  unfold N
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) le)

variable [Nonempty P] [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]

theorem dyadic_iff_boundary (p : P) :
    Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ↔ Boundary t u p := by
  refine ⟨fun h r T hr => ?_,fun h => dyadic_iff_congruent.mpr (boundary_congruent p h)⟩
  obtain ⟨L,K,n,a,hle,hn,ha,hj,hi,price⟩ := choose_price T (1+rate u)
    (1 + Fintype.card (Entry I) + rate t + rate u) (Fintype.card (J p)) (rate t)
  refine ⟨L,K+(1+rate u),a,by unfold Fibres.bits; omega,hj,hi,price,?_⟩
  filter_upwards [linear_window h r L hr] with q good
  obtain ⟨C,fC,M,hc,bit,all⟩ := good
  exact ⟨C,fC,M,hc,bit,fun v N pos sz => grouped_rows M pos (all K n hn N pos sz) p v ha⟩

theorem boundary_gap (p : P) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) →
     ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Boundary t u p → Below t u p) := by
  rw [dyadic_iff_boundary p,exact_iff_below p]


/-- Exact description of a separating pair. The lower bound allows a new
catalogue and the more generous adjusted row tests. -/
theorem price_one (p : P) :
    (Dyadic (fun i => (t i:ℚ)) (fun j => (u j:ℚ)) ∧
     ¬ ExactRestriction (fun i => (t i:ℚ)) (fun j => (u j:ℚ))) ↔
    (Boundary t u p ∧ ∃ r : ℕ, 0 < r ∧ ∀ L k a : ℕ, Fibres.bits t u ≤ k →
      1+Fintype.card (J p) < L → (∀ᶠ q : ℕ in atTop, Tests t u p q r L k a) →
      L ≤ k*2^a) := by
  rw [dyadic_iff_boundary p,exact_iff_below p]
  apply and_congr_right
  intro _
  constructor
  · intro no
    by_contra! bad
    apply no
    intro r hr
    obtain ⟨L,k,a,hk,hj,ok,lt⟩ := bad r hr
    exact ⟨L,k,a,hk,hj,lt,ok⟩
  · rintro ⟨r,hr,all⟩ below
    obtain ⟨L,k,a,hk,hj,lt,ok⟩ := below r hr
    exact lt.not_ge (all L k a hk hj ok)

end
end Eto.Rows
