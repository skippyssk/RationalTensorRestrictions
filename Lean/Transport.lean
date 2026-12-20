import SparseTest

/-! The only functions on the permutation group used below are products of
one-copy tensor evaluations, and indicators of transported colorings. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J : P → Type} {d q : ℕ}

abbrev GroupAt (P : Type) (d : ℕ) := P → Equiv.Perm (Fin d)

def act (σ : GroupAt P d) (x : Fin d → Words I q) : Fin d → Words I q :=
  fun i a p => x (σ p i) a p

def turn (I : P → Type) (q : ℕ) (σ : GroupAt P d) :
    (Fin d → Words I q) ≃ (Fin d → Words I q) where
  toFun := act σ
  invFun := act (fun p => (σ p).symm)
  left_inv := by intro x; funext i a p; simp [act]
  right_inv := by intro x; funext i a p; simp [act]

def key {C : Type} (c : Fin d → C) (σ : GroupAt P d) : P → Fin d → C :=
  fun p i => c ((σ p).symm i)

theorem key_eq {C : Type} (c : Fin d → C) (σ : GroupAt P d) (b : P → Fin d → C) :
    key c σ = b ↔ ∀ p i, b p (σ p i) = c i := by
  constructor
  · rintro rfl p i
    simp [key]
  · intro h
    funext p i
    simpa only [key,Equiv.apply_symm_apply] using (h p ((σ p).symm i)).symm

def base (t : (∀ p,I p) → ℤ) (x : Fin d → ∀ p,I p) (σ : GroupAt P d) : ℤ :=
  ∏ i, t (fun p => x (σ p i) p)

def row (t : (∀ p,I p) → ℤ) (x : Fin d → Words I q) (σ : GroupAt P d) : ℤ :=
  ∏ a, base t (fun i => x i a) σ

theorem row_eq (t : (∀ p,I p) → ℤ) (x : Fin d → Words I q) (σ : GroupAt P d) :
    row t x σ = tpow (tpow t q) d (act σ x) := by
  simp only [tpow_apply,row,base]
  rw [prod_comm]
  rfl

variable [Fintype P] [DecidableEq P]

def Blind (u : (∀ p,J p) → ℤ) (q r k : ℕ) (g : GroupAt P d → ℤ) : Prop :=
  ∀ (C : Type) [Fintype C] (c : Fin d → C), Sparse c r k →
    ∀ (b : P → Fin d → C) (y : Fin d → Words J q),
      (∑ σ, if key c σ = b then g σ * row u y σ else 0) = 0

def Witness (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (q r k : ℕ)
    (g : GroupAt P d → ℤ) : Prop :=
  Blind u q r k g ∧ ∃ x : Fin d → Words I q, (∑ σ, g σ * row t x σ) ≠ 0

def factor {C : Type} (M : C → SiteMatrices I J q) (b : P → Fin d → C)
    (x : Fin d → Words I q) (y : Fin d → Words J q) : ℤ :=
  ∏ p, ∏ i, M (b p i) p (fun a => x i a p) (fun a => y i a p)


theorem grouped_sum {H C : Type} [Fintype H] [Fintype C] [DecidableEq C] (a : H → C) (b : C → ℤ)
    (z : H → ℤ) (hz : ∀ c, (∑ i, if a i = c then z i else 0) = 0) :
    ∑ i, z i * b (a i) = 0 := by
  have e : ∑ c, (∑ i, if a i = c then z i else 0) * b c = 0 := by simp [hz]
  simp only [sum_mul,ite_mul,zero_mul] at e
  rw [sum_comm] at e
  simpa only [Fintype.sum_ite_eq] using e

variable [∀ p,Fintype (J p)]

theorem transport (u : (∀ p,J p) → ℤ) {C : Type} (M : C → SiteMatrices I J q)
    (c : Fin d → C) (x : Fin d → Words I q) (σ : GroupAt P d) :
    Trains.sequence (fun i => contract u (M (c i))) (act σ x) =
      ∑ y : Fin d → Words J q, row u y σ * factor M (key c σ) x y := by
  unfold Trains.sequence contract
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (turn J q σ) _ _ fun y => ?_
  rw [prod_mul_distrib,row_eq]
  apply congrArg₂ (· * ·)
  · rfl
  · unfold factor
    rw [prod_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset P))]
    apply prod_congr rfl
    intro p _
    rw [← Equiv.prod_comp (σ p)]
    simp [key,turn,act]

theorem vanishing {r k : ℕ} {g : GroupAt P d → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Blind u q r k g) {C : Type} [Fintype C] (M : C → SiteMatrices I J q)
    (c : Fin d → C) (hc : Sparse c r k) (x : Fin d → Words I q) :
    ∑ σ, g σ * Trains.sequence (fun i => contract u (M (c i))) (act σ x) = 0 := by
  simp only [transport,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  exact grouped_sum (key c) (fun b => factor M b x y) (fun σ => g σ * row u y σ)
    (fun b => h C c hc b y)

end
end Eto.PermTest
#print axioms Eto.PermTest.vanishing
