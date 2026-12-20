import PermCriterion

/-! Only nonnegative entries bounded by the degree are needed for polarization. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] {d q r k : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

def Tiny (w : Fin d → SiteMatrices I J q) : Prop :=
  ∀ i p a z, 0 ≤ w i p a z ∧ w i p a z ≤ (d : ℤ)

omit [Fintype P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] in
theorem tiny_masks {C : Type} (c : Fin d → C) (x : Fin d → Words I q)
    (y : Fin d → Words J q) (b : P → Fin d → C) (S : Finset (P × Fin d)) :
    Tiny (masks x y b S ∘ c) := by
  intro i p a z
  change 0 ≤ ∑ j, pick x y b S (c i) p a z j ∧
    (∑ j, pick x y b S (c i) p a z j) ≤ (d : ℤ)
  constructor
  · exact sum_nonneg fun j _ => by unfold pick; split <;> norm_num
  · have le : (∑ j, pick x y b S (c i) p a z j) ≤ ∑ _j : Fin d, (1 : ℤ) := by
      apply sum_le_sum
      intro j _
      unfold pick
      split <;> norm_num
    simpa using le

theorem tiny_detect {l : ℕ}
    (pass : ∀ g : GroupAt P d → ℤ, Witness t u q r k g → ∃ σ, 2^l < |g σ|)
    (f : (Fin d → Words I q) → ℤ) (bound : ∀ x, |f x| ≤ 2^l)
    (zero : ∀ w : Fin d → SiteMatrices I J q, Sparse w r k → Tiny w →
      ∑ z, f z * value (contract u) w z = 0) :
    ∑ z, f z * tpow (tpow t q) d z = 0 := by
  by_contra nz
  obtain ⟨x,hx⟩ := nonzero_row f nz
  suffices h : Blind u q r k (fun σ => f (act σ x)) by
    obtain ⟨σ,big⟩ := pass _ ⟨h,x,hx⟩
    exact (bound _).not_gt big
  intro C _ c hc b y
  have z := extract (part f u x y c b) (fun S => by
    rw [← polar_sum]
    exact zero _ (sparse_comp _ hc) (tiny_masks c x y b S))
  refine Eq.trans (sum_congr rfl (fun σ _ => ?_)) z
  rw [part,row_eq]
  exact if_congr (key_eq c σ b) rfl rfl

omit [Fintype P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] [DecidableEq P] in
theorem paste_tiny (w : Fin d → SiteMatrices I J q) (hw : Tiny w) {b : ℕ}
    (sz : d ≤ 2^b) (p : P) (i : Fin (d*q) → I p) (j : Fin (d*q) → J p) :
    0 ≤ paste w p i j ∧ paste w p i j < (2 : ℤ)^(b*d+1) := by
  constructor
  · exact prod_nonneg fun a _ => (hw a p _ _).1
  · unfold paste
    have le : (∏ a, w a p (group d q _ i a) (group d q _ j a)) ≤
        ∏ _a : Fin d, (2:ℤ)^b := prod_le_prod₀ (fun a _ => (hw a p _ _).1)
          fun a _ => (hw a p _ _).2.trans (by exact_mod_cast sz)
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul] at le
    exact le.trans_lt (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))

omit [Fintype P] [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] [DecidableEq P] in
theorem tiny_orbit {w z : Fin d → SiteMatrices I J q} (hw : Tiny w) (h : z ∈ orbit w) :
    Tiny z := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp h
  exact fun i => hw (σ i)

end
end Eto.PermTest
#print axioms Eto.PermTest.tiny_detect
#print axioms Eto.PermTest.paste_tiny
