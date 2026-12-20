import Denominator

/-!
# Decompositions across a selected cut

The factors on each side can be complex. They need not be products across
the individual sites. The actual modular comparison still uses site maps.
-/
namespace Eto.Angle
open scoped Classical
open Eto.Support Eto.Incidence
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    {T W : Type} [Fintype T] [Fintype W] {n : ℕ}

def proj (S : Finset P) (x : ∀ p,J p) : Label J S := fun p => x p.val

def Rect (S : Finset P) (Y : (∀ p,J p) → ℂ) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Label J S → ℂ) (b : Fin r → Label J Sᶜ → ℂ),
    ∀ y, Y y = ∑ k, a k (proj S y) * b k (proj Sᶜ y)

def RectN (S : Finset P) (Y : Grid I n → ℂ) (r : ℕ) : Prop :=
  ∃ (a : Fin r → (Fin n → Label I S) → ℂ) (b : Fin r → (Fin n → Label I Sᶜ) → ℂ),
    ∀ y, Y y = ∑ k, a k (restrictWord S y) * b k (restrictWord Sᶜ y)

theorem RectN.of_index (S : Finset P) (Y : Grid I n → ℂ) (K : Type) [Fintype K]
    (a : K → (Fin n → Label I S) → ℂ) (b : K → (Fin n → Label I Sᶜ) → ℂ)
    (eq : ∀ y, Y y = ∑ k, a k (restrictWord S y) * b k (restrictWord Sᶜ y)) :
    RectN S Y (Fintype.card K) := by
  let e := (Fintype.equivFin K).symm
  refine ⟨fun i => a (e i),fun i => b (e i),fun y => ?_⟩
  rw [eq]
  exact (Equiv.sum_comp e _).symm

def word (Y : T → (∀ p,J p) → ℂ) (w : Fin n → T) (y : Grid J n) : ℂ :=
  ∏ i, Y (w i) (fun p => y p i)

omit [Fintype T] in
theorem word_rect (S : Finset P) (Y : T → (∀ p,J p) → ℂ) (r : T → ℕ)
    (sep : ∀ i, Rect S (Y i) (r i)) (w : Fin n → T) :
    RectN S (word Y w) (∏ i, r (w i)) := by
  choose a b eq using sep
  let K := ∀ i, Fin (r (w i))
  have card : Fintype.card K = ∏ i, r (w i) := by
    simp [K,Fintype.card_pi]
  rw [← card]
  refine RectN.of_index S _ K
    (fun k x => ∏ i, a (w i) (k i) (x i))
    (fun k y => ∏ i, b (w i) (k i) (y i)) ?_
  intro y
  simp only [word,eq,Fintype.prod_sum,Finset.prod_mul_distrib]
  rfl

theorem rect_sum {B : Type} [Fintype B] (S : Finset P) (F : B → Grid I n → ℂ)
    (r : B → ℕ) (sep : ∀ i, RectN S (F i) (r i)) :
    RectN S (fun x => ∑ i, F i x) (∑ i, r i) := by
  choose a b eq using sep
  let K := Σ i, Fin (r i)
  have card : Fintype.card K = ∑ i, r i := by simp [K,Fintype.card_sigma]
  rw [← card]
  refine RectN.of_index S _ K (fun k => a k.1 k.2) (fun k => b k.1 k.2) ?_
  intro x
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => eq i x)

variable [∀ p,Fintype (J p)]

def transform (N : SiteMatrices I J n) (α : ℂ) (Z : Grid J n → ℂ) (x : Grid I n) :=
  α * ∑ y, Z y * ∏ p, (N p (x p) (y p) : ℂ)

theorem RectN.image {S : Finset P} {Z : Grid J n → ℂ} {r : ℕ}
    (hz : RectN S Z r) (N : SiteMatrices I J n) (α : ℂ) :
    RectN S (transform N α Z) r := by
  obtain ⟨a,b,eq⟩ := hz
  refine ⟨fun i x => α * ∑ y, a i y * (blockMap S N x y : ℂ),
    fun i x => ∑ y, b i y * (blockMap Sᶜ N x y : ℂ),fun x => ?_⟩
  have sp (y : Grid J n) :
      (∏ p, (N p (x p) (y p) : ℂ)) =
       (blockMap S N (restrictWord S x) (restrictWord S y) : ℂ) *
       (blockMap Sᶜ N (restrictWord Sᶜ x) (restrictWord Sᶜ y) : ℂ) := by
    have h (U : Finset P) :
        (blockMap U N (restrictWord U x) (restrictWord U y) : ℂ) =
        ∏ p ∈ U, (N p (x p) (y p) : ℂ) := by
      rw [blockMap,Int.cast_prod,← Finset.prod_coe_sort U]
      rfl
    rw [h,h,Finset.prod_mul_prod_compl]
  unfold transform
  simp only [eq,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (splitWord J n S),Fintype.sum_prod_type]
  simp only [sp,split_left,split_right,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem transformed_sum (u : (∀ p,J p) → ℤ) (Y : T → (∀ p,J p) → ℂ)
    (hu : ∀ y, (u y : ℂ) = ∑ i, Y i y) (N : W → SiteMatrices I J n) (α : ℚ) (x : Grid I n) :
    (approximate u (fun _ => α) N x : ℂ) =
      ∑ w : Fin n → T, ∑ j, transform (N j) α (word Y w) x := by
  have eq (y : Grid J n) :
      ((tpow u n (transpose J n y) : ℤ) : ℂ) = ∑ w : Fin n → T, word Y w y := by
    simp only [tpow_apply,Int.cast_prod,hu,Fintype.prod_sum]
    rfl
  unfold approximate
  push_cast
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → T)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (transpose J n)]
  simp only [eq,transform,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end
end Eto.Angle
