import CommonPower
import GlobalTest

/-!
# A two-site diagonal tensor with spectators

The two output alphabets can have repeated labels. Other sites carry
the all-ones vector, while the supply is arbitrary at every site.
-/
namespace Eto
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open Filter
noncomputable section

variable {P D : Type} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
variable {I J : P → Type} {n : ℕ}

def PairTarget (p q : P) (f : I p → D) (g : I q → D) (x : ∀ s, I s) : ℤ :=
  if f (x p) = g (x q) then 1 else 0

namespace Pair

variable (p q : P) (f : I p → D) (g : I q → D) (s : D → I p) (r : D → I q)
    (base : ∀ i, I i)

def insertWord (a b : Fin n → D) : Words I n :=
  fun k => Function.update (Function.update base p (s (a k))) q (r (b k))

omit [Fintype P] [Fintype D] [DecidableEq P] in
theorem target_word (x : Words I n) :
    tpow (PairTarget p q f g) n x =
      if (fun k => f (x k p)) = (fun k => g (x k q)) then 1 else 0 := by
  rw [tpow_apply]
  split
  · next h =>
      simp [PairTarget,show ∀ k, f (x k p) = g (x k q) from fun k => congrFun h k]
  · next h =>
      have hh : ∃ k, f (x k p) ≠ g (x k q) := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨k,hk⟩ := hh
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [PairTarget,hk])

omit [Fintype P] [Fintype D] in
theorem diagonal (hpq : p ≠ q) (hf : Function.RightInverse s f) (hg : Function.RightInverse r g)
    (a b : Fin n → D) :
    tpow (PairTarget p q f g) n (insertWord p q s r base a b) =
      if a = b then 1 else 0 := by
  rw [target_word]
  simp [insertWord,hpq,hf _,hg _]

private theorem split {p q : P} (hpq : p ≠ q) (m : P → ℚ) :
    (∏ i, m i) = m p * (m q * ∏ i ∈ (Finset.univ.erase p).erase q, m i) := by
  rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm,Finset.mem_univ q⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ p)]

def composed (N : SiteMatrices I J n) (A B : (Fin n → D) → (Fin n → D) → ℚ) :
    KMatrix ℚ I J n :=
  Function.update (Function.update
    (fun i _ y => (N i (fun _ => base i) y : ℚ) : KMatrix ℚ I J n) p
    (fun x y => ∑ a, A (fun k => f (x k)) a * (N p (s ∘ a) y : ℚ))) q
    (fun x y => ∑ b, B (fun k => g (x k)) b * (N q (r ∘ b) y : ℚ))

omit [DecidableEq D] in
theorem composed_entry (hpq : p ≠ q) (N : SiteMatrices I J n)
    (A B : (Fin n → D) → (Fin n → D) → ℚ) (x : Words I n) (y : Words J n) :
    (∏ i, composed p q f g s r base N A B i (fun k => x k i) (fun k => y k i)) =
      ∑ a, ∑ b, A (fun k => f (x k p)) a * B (fun k => g (x k q)) b *
        ∏ i, (N i (fun k => insertWord p q s r base a b k i) (fun k => y k i) : ℚ) := by
  rw [split hpq]
  simp only [composed, Function.update_of_ne hpq, Function.update_self,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [split hpq (fun i => (N i (fun k => insertWord p q s r base a b k i)
    (fun k => y k i) : ℚ))]
  have rest :
      (∏ i ∈ (Finset.univ.erase p).erase q,
        composed p q f g s r base N A B i (fun k => x k i) (fun k => y k i)) =
      ∏ i ∈ (Finset.univ.erase p).erase q, (N i
        (fun k => insertWord p q s r base a b k i) (fun k => y k i) : ℚ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    simp only [composed,insertWord,Function.update_of_ne hi.1,Function.update_of_ne hi.2.1]
  unfold composed at rest
  rw [rest]
  simp only [insertWord,Function.update_of_ne hpq,Function.update_self,Function.comp_def]
  ring

end Pair
end
end Eto
