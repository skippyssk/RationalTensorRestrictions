import Avoid
import MixedCover
import RichMask

/-! # An adaptive obstruction to binary product filters on a prescribed list -/
namespace Eto.Hidden
open Eto.MixedCover
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.TensorRate
open Chain (Bits ones)

abbrev X (n : ℕ) := Fin n → Fin 2
abbrev Recipe (n k r : ℕ) := Fin r → Fin k × (X n → Bool) × (X n → Bool)

variable {n k r : ℕ}

def indicator (D : Recipe n k r) (x : X n × X n) (w : Fin r) : ℚ :=
  if (D w).2.1 x.1 ∧ (D w).2.2 x.2 then 1 else 0

def table (D : Recipe n k r) (a : (X n × X n) × Fin (k+1)) (w : Fin r) : ℚ :=
  indicator D a.1 w * (Chain.row n (D w).1 a.2 : ℚ)

def pairWord (x : X n × X n) : Words Bits n := fun i => ![x.1 i,x.2 i,0]

def recipe (j : Fin r → Fin k) (g : Fin r → Gate Bits n) : Recipe n k r :=
  fun w => (j w, (fun x => decide (g w 0 x = 1 ∧ g w 2 (fun _ => 0) = 1)),
    fun y => decide (g w 1 y = 1))

theorem view (j : Fin r → Fin k) (g : Fin r → Gate Bits n)
    (hg : ∀ w p x, g w p x = 0 ∨ g w p x = 1) (x : X n × X n) (w : Fin r) :
    indicator (recipe j g) x w = (weight (g w) (pairWord x) : ℚ) := by
  change _ = ((∏ p : Fin 3, g w p (fun i => pairWord x i p) : ℤ) : ℚ)
  rw [Fin.prod_univ_three]
  change _ = ((g w 0 x.1 * g w 1 x.2 * g w 2 (fun _ => 0) : ℤ) : ℚ)
  rcases hg w 0 x.1 with h|h <;>
    rcases hg w 1 x.2 with h'|h' <;>
    rcases hg w 2 (fun _ => 0) with h''|h'' <;>
    simp [indicator,recipe,h,h',h'']

theorem hard_table (hn : 0 < n)
    (count : (k * (2^(2^n) * 2^(2^n)))^r * (2^n*2^n*(k+1)+1)^r * k^(2^n*2^n)
      < (k+1)^(2^n*2^n)) :
    ∃ C : X n → X n → Fin (k+1),
      ∀ (j : Fin r → Fin k) (g : Fin r → Gate Bits n),
      (∀ w p x, g w p x = 0 ∨ g w p x = 1) →
      ¬ Passes y (fun w => trim (g w) (masks C (j w))) (tpow ones n) := by
  have none (D : Recipe n k r) (x : X n × X n) (c : Fin r → ℚ) :
      ∃ i, table D (x,i) ⬝ᵥ c ≠ 1 :=
    forbidden hn (fun w => (D w).1) (indicator D x) c
  obtain ⟨C,hC⟩ := avoid table none (by
    simpa only [Recipe,X,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool] using count)
  let f (x y : X n) := C (x,y)
  refine ⟨f, fun j g hg ok => ?_⟩
  obtain ⟨c,hc⟩ := (integral_span_iff (tpow ones n) (fun w =>
    contract y (trim (g w) (masks f (j w))))).mp ok.2
  apply hC (recipe j g) c
  intro x
  have eq := hc (pairWord x)
  have value : tpow ones n (pairWord x) = 1 := by simp [ones]
  rw [value,Int.cast_one] at eq
  rw [eq]
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_comm (c w),contract_trim,masks_row,Int.cast_mul]
  unfold table
  rw [view j g hg]
  rfl

end Eto.Hidden
