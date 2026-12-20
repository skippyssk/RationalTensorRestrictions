import Transport

/-! Elementary site matrices indexed by subsets extract prescribed rows. -/
namespace Eto.PermTest
open Trains Finset OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} {d q r k : ℕ}
  {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

variable {C : Type}

def pick (x : Fin d → Words I q) (y : Fin d → Words J q) (b : P → Fin d → C)
    (S : Finset (P × Fin d)) (l : C) (p : P) (a : Fin q → I p) (z : Fin q → J p)
    (j : Fin d) : ℤ :=
  if (p,j) ∈ S ∧ b p j = l ∧ (fun v => x j v p) = a ∧ (fun v => y j v p) = z
  then 1 else 0

def masks (x : Fin d → Words I q) (y : Fin d → Words J q) (b : P → Fin d → C)
    (S : Finset (P × Fin d)) : C → SiteMatrices I J q :=
  fun l p a z => ∑ j, pick x y b S l p a z j

def moved (g : P → Fin d → Fin d) (x : Fin d → Words I q) : Fin d → Words I q :=
  fun i a p => x (g p i) a p

theorem selected (x : Fin d → Words I q) (y : Fin d → Words J q) (b : P → Fin d → C)
    (S : Finset (P × Fin d)) (c : Fin d → C) (g : P → Fin d → Fin d)
    (w : Fin d → Words I q) (z : Fin d → Words J q) :
    (∏ p, ∏ i, pick x y b S (c i) p (fun a => w i a p) (fun a => z i a p) (g p i)) =
    if (∀ p i, (p,g p i) ∈ S) ∧ (∀ p i, b p (g p i) = c i) ∧
      moved g x = w ∧ moved g y = z then 1 else 0 := by
  have eq : (∀ p i, (p,g p i) ∈ S ∧ b p (g p i) = c i ∧
      (fun a => x (g p i) a p) = (fun a => w i a p) ∧
      (fun a => y (g p i) a p) = (fun a => z i a p)) ↔
      (∀ p i, (p,g p i) ∈ S) ∧ (∀ p i, b p (g p i) = c i) ∧
      moved g x = w ∧ moved g y = z := by
    constructor
    · intro h
      exact ⟨fun p i => (h p i).1,fun p i => (h p i).2.1,
        funext fun i => funext fun a => funext fun p => congrFun (h p i).2.2.1 a,
        funext fun i => funext fun a => funext fun p => congrFun (h p i).2.2.2 a⟩
    · rintro ⟨h,hb,rfl,rfl⟩ p i
      exact ⟨h p i,hb p i,rfl,rfl⟩
  simp only [pick,prod_boole,mem_univ,forall_true_left]
  exact if_congr eq rfl rfl

theorem sparse_comp {D : Type} (M : C → D) {c : Fin d → C} (hc : Sparse c r k) :
    Sparse (M ∘ c) r k := by
  obtain ⟨s,hs,ex⟩ := hc
  refine ⟨s.image M,card_image_le.trans hs,(card_le_card ?_).trans ex⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2 (mem_image_of_mem M e)⟩

end
end Eto.PermTest
#print axioms Eto.PermTest.selected
