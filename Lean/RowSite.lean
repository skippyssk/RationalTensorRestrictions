import RowDecode

/-! Keep the catalogue fixed away from one chosen site. Open that site to new row-by-row choices. -/
namespace Eto.Rows
open Lift PermTest Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open scoped Classical
noncomputable section
variable {P : Type} {I J K : P → Type} {H C D : Type} {d q r m b c l k a : ℕ} {R : ℤ}
  [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}

variable [∀ p, Fintype (I p)]

abbrev out (I : P → Type) (p : P) (q : ℕ) := Fin q → I p

def replaceAt (p : P) (v : out I p q) (x : Words I q) : Words I q :=
  (pack I q).symm (Function.update (pack I q x) p v)

def basisAt (M : SiteMatrices I J q) (p : P) (j : out J p q) : SiteMatrices I J q :=
  Function.update M p (fun _ z => if j = z then 1 else 0)

def supply (u : Entry J → ℤ) (M : C → SiteMatrices I J q) (p : P) :
    (C × out J p q) → Words I q → ℤ :=
  fun w => contract u (basisAt (M w.1) p w.2)

def demand (t : Entry I → ℤ) (q : ℕ) (p : P) (v : out I p q) : Words I q → ℤ :=
  fun x => tpow t q (replaceAt p v x)

omit [Fintype P] [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] in
theorem binaryAt (M : SiteMatrices I J q) (bit : ∀ i x y, M i x y = 0 ∨ M i x y = 1)
    (p : P) (j : out J p q) (i : P) (x : out I i q) (y : out J i q) :
    basisAt M p j i x y = 0 ∨ basisAt M p j i x y = 1 := by
  by_cases e : i = p
  · subst i
    simp [basisAt]
    exact em' _
  simpa [basisAt,e] using bit i x y

omit [∀ p, Fintype (I p)] [∀ p,Fintype (J p)] in
theorem peel {A : Type} [CommMonoid A] (p : P)
    (M : ∀ i, out I i q → out J i q → A) (x : Entry (Block I q)) (y : Entry (Block J q)) :
    (∏ i, M i (x i) (y i)) =
      M p (x p) (y p) * ∏ i ∈ univ.erase p, M i (x i) (y i) :=
  (mul_prod_erase _ (fun i => M i (x i) (y i)) (mem_univ p)).symm

omit [∀ p, Fintype (I p)] [∀ p,Fintype (J p)] in
theorem peel_basis (M : SiteMatrices I J q) (p : P) (j : out J p q)
    (x : Entry (Block I q)) (y : Entry (Block J q)) :
    (∏ i, basisAt M p j i (x i) (y i)) =
      (if j = y p then 1 else 0) * ∏ i ∈ univ.erase p, M i (x i) (y i) := by
  rw [peel p]
  simp only [basisAt,Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

omit [∀ p, Fintype (I p)] in
theorem basis_sum (u : Entry J → ℤ) (M : SiteMatrices I J q) (p : P)
    (v : out I p q) (x : Words I q) :
    contract u M (replaceAt p v x) =
      ∑ j, M p v j * contract u (basisAt M p j) x := by
  unfold contract
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  change (∏ i, u (y i)) * (∏ i, M i (Function.update (pack I q x) p v i)
    (pack J q y i)) = ∑ j, M p v j * ((∏ i, u (y i)) *
      ∏ i, basisAt M p j i (pack I q x i) (pack J q y i))
  rw [peel p,Function.update_self]
  simp only [peel_basis,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  rw [mul_left_comm]
  congr 2
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]


omit [∀ p, Fintype (I p)] in
theorem basis_linear (u : Entry J → ℤ) (M : SiteMatrices I J q) (p : P)
    (b : out I p q → out J p q → ℝ) (x : Words I q) :
    pull (Function.update (fromInt M) p b) (power u q) (pack I q x) =
      ∑ j, b (pack I q x p) j * (contract u (basisAt M p j) x:ℝ) := by
  unfold pull
  rw [← Equiv.sum_comp (pack J q)]
  simp only [contract,Int.cast_sum,Int.cast_mul,Int.cast_prod,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  change (power u q (pack J q y)) *
    (∏ i, Function.update (fromInt M) p b i (pack I q x i) (pack J q y i)) =
    ∑ j, b (pack I q x p) j * ((∏ i, (u (y i):ℝ)) *
      ∏ i, (basisAt M p j i (pack I q x i) (pack J q y i):ℝ))
  rw [peel p,Function.update_self]
  have val : power u q (pack J q y) = ∏ i, (u (y i):ℝ) := by
    simp [power]
  have term (j : out J p q) :
      (∏ i, (basisAt M p j i (pack I q x i) (pack J q y i):ℝ)) =
        (if j = pack J q y p then 1 else 0) *
          ∏ i ∈ univ.erase p, (M i (pack I q x i) (pack J q y i):ℝ) := by
    exact_mod_cast peel_basis M p j (pack I q x) (pack J q y)
  simp only [val,term,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  rw [mul_left_comm]
  congr 2
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]; rfl


omit [∀ p,Fintype (I p)] in
theorem assemble [Fintype C] (M : C → SiteMatrices I J q) (p : P)
    (inside : ∀ v, rat (demand t q p v) ∈ hull (supply u M p)) :
    ∃ B : C → out I p q → out J p q → ℝ, ∀ x,
      power t q x = ∑ i, pull (Function.update (fromInt (M i)) p (B i)) (power u q) x := by
  choose z hz using fun v => hull_sum (inside v)
  refine ⟨fun i v j => z v (i,j),fun x => ?_⟩
  have val := hz (x p) ((pack I q).symm x)
  have eq : replaceAt p (x p) ((pack I q).symm x) = (pack I q).symm x := by
    simp [replaceAt]
  rw [Fintype.sum_prod_type,demand,eq] at val
  apply val.trans
  exact sum_congr rfl fun i _ => (basis_linear u (M i) p (fun v j => z v (i,j))
    ((pack I q).symm x)).symm

theorem rebuilt [Fintype C] (M : C → SiteMatrices I J q) (p : P)
    (hc : Fintype.card C ≤ r)
    (inside : ∀ v, rat (demand t q p v) ∈ hull (supply u M p)) :
    Via t u q r Exact := by
  obtain ⟨B,h⟩ := assemble M p inside
  refine ⟨Block I q,inferInstance,C,Unit,inferInstance,inferInstance,
    fun i => Function.update (fromInt (M i)) p (B i),
    fun _ x => tpow t q ((pack I q).symm x),fun _ _ => 1,fun _ => 1,idMap _,hc,?_,?_⟩
  · intro j x
    simp only [Lift.Exact,one_mul]
    exact h x
  · funext x
    simp [pull_id,power]

end
end Eto.Rows
