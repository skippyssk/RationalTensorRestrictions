import Analytic

/-! Real site transformations between arbitrary finite formats.
The color test is inherited from the original integral supply. -/
namespace Eto.Lift
open PermTest Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {C : Type} {d q : ℕ}

abbrev Block (J : P → Type) (q : ℕ) : P → Type := fun p => Fin q → J p
abbrev Maps (K J : P → Type) := ∀ p, K p → J p → ℝ

def pack (J : P → Type) (q : ℕ) : Words J q ≃ Entry (Block J q) where
  toFun x p a := x a p
  invFun x a p := x p a
  left_inv _ := rfl
  right_inv _ := rfl

def power (u : Entry J → ℤ) (q : ℕ) (x : Entry (Block J q)) : ℝ :=
  (tpow u q ((pack J q).symm x) : ℤ)

def rep (σ : GroupAt P d) (x : Fin d → Entry J) : Fin d → Entry J :=
  fun i p => x (σ p i) p

def twist (J : P → Type) (σ : GroupAt P d) :
    (Fin d → Entry J) ≃ (Fin d → Entry J) where
  toFun := rep σ
  invFun := rep (fun p => (σ p).symm)
  left_inv := by intro x; funext i p; simp [rep]
  right_inv := by intro x; funext i p; simp [rep]

theorem row_real (u : Entry J → ℤ) (x : Fin d → Entry (Block J q)) (σ : GroupAt P d) :
    (row u (fun i => (pack J q).symm (x i)) σ : ℝ) =
      ∏ i, power u q (rep σ x i) := by
  rw [row_eq,tpow_apply,Int.cast_prod]
  rfl

variable [Fintype P] [DecidableEq P]

def pull [∀ p,Fintype (J p)] (M : Maps K J) (v : Entry J → ℝ) (x : Entry K) : ℝ :=
  ∑ y, v y * ∏ p, M p (x p) (y p)

def idMap (J : P → Type) : Maps J J := fun _ i j => if i = j then 1 else 0

omit [DecidableEq P] in
theorem point_eq (x y : Entry J) :
    (∏ p, if x p = y p then (1:ℝ) else 0) = if x = y then 1 else 0 := by
  by_cases e : x = y
  · simp [e]
  rw [ite_eq_right e]
  obtain ⟨p,hp⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

theorem pull_id [∀ p,Fintype (J p)] (v : Entry J → ℝ) (x : Entry J) :
    pull (idMap J) v x = v x := by
  simp [pull,idMap,point_eq]

def test (v : Entry J → ℝ) (g : GroupAt P d → ℤ) : Prop :=
  ∀ x : Fin d → Entry J, (∑ σ, (g σ : ℝ) * ∏ i, v (rep σ x i)) = 0

theorem test_power (t : Entry I → ℤ) {g : GroupAt P d → ℤ}
    (h : test (power t q) g) (x : Fin d → Words I q) : (∑ σ, g σ * row t x σ) = 0 := by
  have e := h (fun i => pack I q (x i))
  simp only [← row_real] at e
  change (∑ σ, (g σ : ℝ) * (row t x σ : ℝ)) = 0 at e
  exact_mod_cast e

theorem group_by {H C : Type} [Fintype H] [Fintype C] [DecidableEq C] (a : H → C)
    (b : C → ℝ) (z : H → ℝ) (hz : ∀ c, (∑ i, if a i = c then z i else 0) = 0) :
    ∑ i, z i * b (a i) = 0 := by
  have e : ∑ c, (∑ i, if a i = c then z i else 0) * b c = 0 := by simp [hz]
  simp only [sum_mul,ite_mul,zero_mul] at e
  rw [sum_comm] at e
  simpa only [Fintype.sum_ite_eq] using e

def factors (M : C → Maps K J) (b : P → Fin d → C)
    (x : Fin d → Entry K) (y : Fin d → Entry J) : ℝ :=
  ∏ p, ∏ i, M (b p i) p (x i p) (y i p)

variable [∀ p,Fintype (J p)]

theorem image_sum (v : Entry J → ℝ) (M : C → Maps K J) (c : Fin d → C)
    (x : Fin d → Entry K) (σ : GroupAt P d) :
    (∏ i, pull (M (c i)) v (rep σ x i)) =
      ∑ y : Fin d → Entry J, (∏ i, v (rep σ y i)) * factors M (key c σ) x y := by
  unfold pull
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (twist J σ) _ _ fun y => ?_
  rw [prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · rfl
  · unfold factors
    rw [prod_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset P))]
    apply prod_congr rfl
    intro p _
    rw [← Equiv.prod_comp (σ p)]
    simp [key,twist,rep]

theorem transport_real (v : Entry J → ℝ) [Fintype C] (M : C → Maps K J)
    (c : Fin d → C) (g : GroupAt P d → ℤ)
    (h : ∀ (b : P → Fin d → C) (y : Fin d → Entry J),
      (∑ σ, if key c σ = b then (g σ : ℝ) * ∏ i, v (rep σ y i) else 0) = 0)
    (x : Fin d → Entry K) : (∑ σ, (g σ : ℝ) * ∏ i, pull (M (c i)) v (rep σ x i)) = 0 := by
  simp only [image_sum,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  exact group_by (key c) (fun b => factors M b x y) (fun σ => g σ * ∏ i, v (rep σ y i))
    (fun b => h b y)

theorem test_pull {v : Entry J → ℝ} {g : GroupAt P d → ℤ} (h : test v g)
    (M : Maps K J) : test (pull M v) g := by
  intro x
  apply transport_real v (fun _ : Unit => M) (fun _ => ()) g _ x
  intro b y
  have e (σ : GroupAt P d) : key (fun _ => ()) σ = b := Subsingleton.elim _ _
  simpa only [e,ite_true] using h y

theorem color_vanish {r k : ℕ} {g : GroupAt P d → ℤ} {u : Entry J → ℤ}
    (h : Blind u q r k g) [Fintype C] (M : C → Maps K (Block J q))
    (c : Fin d → C) (hc : Sparse c r k) (x : Fin d → Entry K) :
    (∑ σ, (g σ : ℝ) * ∏ i, pull (M (c i)) (power u q) (rep σ x i)) = 0 := by
  apply transport_real _ _ _ _ _ x
  intro b y
  simp only [← row_real]
  exact_mod_cast h C c hc b (fun i => (pack J q).symm (y i))

def fromInt (M : SiteMatrices I J q) : Maps (Block I q) (Block J q) :=
  fun p i j => M p i j

theorem fromInt_apply (M : SiteMatrices I J q) (u : Entry J → ℤ)
    (x : Entry (Block I q)) :
    pull (fromInt M) (power u q) x = (contract u M ((pack I q).symm x) : ℝ) := by
  unfold pull contract
  rw [← Equiv.sum_comp (pack J q)]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod]
  refine sum_congr rfl fun y _ => ?_
  unfold power
  rw [tpow_apply,Int.cast_prod]
  rfl

end
end Eto.Lift
