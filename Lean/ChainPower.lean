import FullBase
import LongChain

/-!
# Neighbor rows realized by binary local maps on exact tensor powers

All tensors here are the same three-site all-ones tensor on binary
alphabets. The color is read from the first output word. The other
two sites accept only the zero input word. On the first site one or
all input words survive according to the prescribed neighboring color.
-/

namespace Eto.Chain
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate

abbrev Bits (_ : Fin 3) := Fin 2

def ones (_ : ∀ p, Bits p) : ℤ := 1

variable {n k l : ℕ}

def gate (f : (Fin n → Fin 2) → Fin (k+1)) (j : Fin k) : SiteMatrices Bits Bits n :=
  fun p a s =>
    if p = 0 then
      if (s = (fun _ => 0) ∧ f a = j.castSucc) ∨
          f a = j.succ then 1 else 0
    else if s = (fun _ => 0) then 1 else 0

theorem gate_binary (f : (Fin n → Fin 2) → Fin (k+1)) (j : Fin k)
    (p : Fin 3) (a s : Fin n → Fin 2) :
    gate f j p a s = 0 ∨ gate f j p a s = 1 := by
  unfold gate
  split <;> split <;> simp

private def column (v : Fin n → Fin 2) : Words Bits n :=
  fun i p => if p = 0 then v i else 0

theorem gate_row (f : (Fin n → Fin 2) → Fin (k+1)) (j : Fin k)
    (a : Words Bits n) :
    contract ones (gate f j) a = row n j (f fun i => a i 0) := by
  let T (s : Words Bits n) := ∏ p, gate f j p (fun i => a i p) (fun i => s i p)
  have inj : Function.Injective (column (n := n)) := fun _ _ h =>
    funext fun i => congrFun (congrFun h i) 0
  have support (s : Words Bits n) (hs : s ∉ Set.range (column (n := n))) : T s = 0 := by
    by_contra he
    have live (p : Fin 3) : gate f j p (fun i => a i p) (fun i => s i p) ≠ 0 :=
      fun eq => he (Finset.prod_eq_zero (Finset.mem_univ p) eq)
    have zero (p : Fin 3) (hp : p ≠ 0) : (fun i => s i p) = (fun _ => 0) := by
      by_contra h
      exact live p (by simp [gate,hp,h])
    refine hs ⟨fun i => s i 0,?_⟩
    funext i p
    by_cases hp : p = 0
    · subst p
      rfl
    · simpa [column,hp] using (congrFun (zero p hp) i).symm
  have eq : contract ones (gate f j) a = ∑ v : Fin n → Fin 2, T (column v) := by
    simp only [contract,ones,Finset.prod_const_one,one_mul]
    exact (Fintype.sum_of_injective column inj _ T support (fun _ => rfl)).symm
  have diff : j.castSucc ≠ j.succ := by
    intro h
    have e := congrArg Fin.val h
    simp at e
  rw [eq]
  by_cases h : f (fun i => a i 0) = j.castSucc
  · simp [row,T,Fin.prod_univ_three,gate,column,h,diff]
  by_cases h' : f (fun i => a i 0) = j.succ
  · simp [row,T,Fin.prod_univ_three,gate,column,h',Ne.symm diff]
  simp [row,T,Fin.prod_univ_three,gate,h,h']

/-- The same family of k binary maps passes every test of height l
but fails a test without the height bound. -/
theorem power (hn : 0 < n) (cap : k+1 ≤ 2^n) (small : 2^(3*n) * 2^l < 2^(n*k)) :
    ∃ M : Fin k → SiteMatrices Bits Bits n,
      (∀ w p i j, M w p i j = 0 ∨ M w p i j = 1) ∧
      (∀ e : Words Bits n → ℤ, (∀ a, |e a| ≤ (2:ℤ)^l) →
        (∀ w, ∑ a, e a * contract ones (M w) a = 0) →
        ∑ a, e a * tpow ones n a = 0) ∧
      ∃ e : Words Bits n → ℤ, (∀ w, ∑ a, e a * contract ones (M w) a = 0) ∧
        ∑ a, e a * tpow ones n a ≠ 0 := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card (Fin n → Fin 2) by
      simpa [Fintype.card_fun] using cap)
  let f := Function.invFun g
  let color (a : Words Bits n) := f (fun i => a i 0)
  have onto : Function.Surjective color := fun i =>
    ⟨fun t _ => g i t,Function.leftInverse_invFun g.injective i⟩
  have size : Fintype.card (Words Bits n) * 2^l < 2^(n*k) := by
    change Fintype.card (Fin n → Fin 3 → Fin 2) * 2^l < _
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,← pow_mul]
    exact small
  have one (a : Words Bits n) : tpow ones n a = 1 := by simp [ones]
  refine ⟨gate f, gate_binary f, ?_, ?_⟩
  · intro e he hz
    simp only [one,mul_one]
    apply short n color size e he
    simpa only [gate_row, color] using hz
  · obtain ⟨e,hz,ne⟩ := long n hn color onto
    refine ⟨e,?_,by simpa only [one,mul_one] using ne⟩
    simpa only [gate_row, color] using hz

end Eto.Chain

#print axioms Eto.Chain.power
