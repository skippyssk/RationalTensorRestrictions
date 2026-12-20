import RowPrimes

/-! Combine independently recovered output rows in one integral tensor, using a register that only the chosen site needs to read. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]

abbrev stack (I : P → Type) (q : ℕ) (H : Type) : P → Type :=
  fun i => out I i q × Option H

def attach (p : P) (x : Entry (Block I q)) (h : Option H) : Entry (stack I q H) :=
  fun i => (x i,if i = p then h else none)

def drop (y : Entry (stack I q H)) : Entry (Block I q) := fun i => (y i).1

def decoder [Fintype H] (p : P) (b : out I p q → Option H → ℝ) :
    Maps (Block I q) (stack I q H) :=
  Function.update (fun _ x y => if (x, none) = y then 1 else 0)
    p (fun x y => ∑ h, b x h * (if (x,h) = y then 1 else 0))

omit [∀ p,Fintype (I p)] in
theorem decoding [Fintype H] (p : P) (b : out I p q → Option H → ℝ)
    (x : Entry (Block I q)) (y : Entry (stack I q H)) :
    (∏ i, decoder p b i (x i) (y i)) =
      ∑ h, b (x p) h * (if attach p x h = y then 1 else 0) := by
  rw [← mul_prod_erase _ (fun i => decoder p b i (x i) (y i)) (mem_univ p)]
  simp only [decoder,Function.update_self,sum_mul]
  apply sum_congr rfl
  intro h _
  have pe : (if attach p x h = y then (1:ℝ) else 0) = ∏ i,
      if attach p x h i = y i then (1:ℝ) else 0 := by
    by_cases he : attach p x h = y
    · subst y
      simp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact (ite_eq_right he).trans (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  rw [pe,mul_assoc,← mul_prod_erase _ (fun i =>
    if attach p x h i = y i then (1:ℝ) else 0) (mem_univ p)]
  apply congrArg (b (x p) h * ·)
  congr 1
  · simp [attach]
  apply prod_congr rfl
  intro i hi
  simp [attach,(mem_erase.mp hi).1]

theorem evaluate [Fintype H] (p : P) (b : out I p q → Option H → ℝ)
    (x : Entry (Block I q)) (v : Entry (stack I q H) → ℝ) :
    pull (decoder p b) v x = ∑ h, b (x p) h * v (attach p x h) := by
  simp only [pull,decoding,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp [mul_ite,mul_comm]



def raiseAt (M : SiteMatrices I J q) (p : P) (c : Option H → out J p q → ℝ) :
    Maps (stack I q H) (Block J q) :=
  Function.update (fun i x y => (M i x.1 y:ℝ)) p (fun x y => c x.2 y)

omit [∀ p,Fintype (I p)] in
theorem stack_formula (M : SiteMatrices I J q) (p : P) (c : Option H → out J p q → ℝ)
    (x : Entry (stack I q H)) :
    pull (raiseAt M p c) (power u q) x =
      ∑ j, c (x p).2 j * (contract u (basisAt M p j) ((pack I q).symm (drop x)):ℝ) := by
  refine Eq.trans ?_ (basis_linear u M p (fun _ => c (x p).2) ((pack I q).symm (drop x)))
  unfold pull
  refine sum_congr rfl fun y _ => congrArg (power u q y * ·) (prod_congr rfl ?_)
  intro i _
  by_cases he : i = p
  · subst i
    simp [raiseAt]
  simp [raiseAt,he,drop,fromInt]



set_option maxHeartbeats 800000 in
theorem stack_via [Fintype C] [Fintype H] (M : C → SiteMatrices I J q)
    (p : P) (hc : Fintype.card C ≤ r) (V : Option H → Words I q → ℤ) {N : ℕ}
    (cap : ∀ j x, |V j x| ≤ 2^k) (valid : ∀ j, MatchMod (supply u M p) (V j) N)
    (eq : ∀ v, rat (demand t q p v) ∈ hull V) :
    Via t u q r (Residue k N) := by
  choose z hz using valid
  choose b hb using fun v => hull_sum (eq v)
  let K := stack I q H
  let U : Entry K → ℤ := fun x => V (x p).2 ((pack I q).symm (drop x))
  let G : C → Maps K (Block J q) := fun i => raiseAt (M i) p (fun h j => z h (i,j))
  refine ⟨K,inferInstance,C,Unit,inferInstance,inferInstance,G,fun _ => U,fun _ _ => 1,
    fun _ => 1,decoder p b,hc,?_,?_⟩
  · intro j x
    let w := (pack I q).symm (drop x)
    have key := inner_residue (A := supply u M p) (v := V (x p).2) (d := z (x p).2)
      (x := w) (cap _ _) (hz _ _)
    rw [Fintype.sum_prod_type] at key
    simp only [one_mul,G,stack_formula]
    exact key
  · funext x
    simp only [Fintype.sum_unique,one_mul,evaluate]
    have he := hb (x p) ((pack I q).symm x)
    have e : replaceAt p (x p) ((pack I q).symm x) = (pack I q).symm x := by
      simp [replaceAt]
    rw [demand,e] at he
    apply he.trans
    apply sum_congr rfl
    intro h _
    simp only [U,attach,ite_true]
    rfl


theorem via_of_rows [Fintype C] (M : C → SiteMatrices I J q)
    (p : P) (hc : Fintype.card C ≤ r) {N : ℕ}
    (h : ∀ v, ∃ a, Recover (supply u M p) (demand t q p v) k a N) :
    Via t u q r (Residue k N) := by
  choose a ha using h
  unfold Recover at ha
  choose D fD V _sz cap ok inside using ha
  let H := Σ v, D v
  let U : Option H → Words I q → ℤ := fun j => j.elim 0 (fun i => V i.1 i.2)
  apply stack_via M p hc U
  · rintro (_|⟨v,j⟩) x
    · simp [U]
    exact cap v j x
  · rintro (_|⟨v,j⟩)
    · exact ⟨fun _ => 0,fun x => by simp [U]⟩
    exact ok v j
  · intro v
    apply (show hull (V v) ≤ hull U from ?_) (inside v)
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨some ⟨v,j⟩,rfl⟩

end
end Eto.Rows
