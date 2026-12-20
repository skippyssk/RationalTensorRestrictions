import FlatRank
import ExactOne

/-! # Reading the complement of one site by a rational left inverse -/
namespace Eto.Hub
open Eto.Incidence Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
variable [∀ p,Fintype (J p)] (c : P)

abbrev Leaves (J : P → Type) := Label J ({c} : Finset P)ᶜ

def rest (b : ∀ p, J p) : Leaves c J := fun p => b p.val

def row (J : P → Type) : Label J {c} ≃ J c :=
  Equiv.piUnique (fun i : ↥({c} : Finset P) => J i.val)

def split (J : P → Type) : (∀ p,J p) ≃ Label J {c} × Leaves c J :=
  ((pairIndex (sides J {c})).trans (joinSites J {c})).symm

theorem read_label (y : (∀ p,J p) → ℚ)
    (L : Matrix (Leaves c J) (Label J {c}) ℚ) (hy : L * flatten {c} y = 1)
    (z : Leaves c J) (f : Leaves c J → ℚ) :
    ∑ b, y b * L z ((row c J).symm (b c)) * f (rest c b) = f z := by
  let D := Label J {c} × Leaves c J
  let g (d : D) := L z d.1 * flatten {c} y d.1 d.2 * f d.2
  calc
    _ = ∑ d, g d := by
      refine Fintype.sum_equiv (split c J) _ _ fun b => ?_
      have eq : (row c J).symm (b c) = fun p : ↥({c} : Finset P) => b p.val := by
        apply (row c J).injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [eq,mul_comm (y b)]
      change _ = L z (fun p => b p.val) * flatten {c} y (fun p => b p.val)
        (fun p => b p.val) * f (rest c b)
      rw [flatten_entry]
    _ = ∑ d : Leaves c J, (L * flatten {c} y) z d * f d := by
      unfold g D
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp only [Matrix.mul_apply,Finset.sum_mul]
    _ = _ := by simp [hy, Matrix.one_apply,ite_mul]

variable {K : P → Type} [∀ p, Fintype (K p)]

/-- A fixed choice of latent labels at every site yields one tuple at the leaves. -/
def delivery (e : ∀ p, p ≠ c → K p ≃ J p) (z : ∀ p,K p) : Leaves c J :=
  fun p => e p.val (Finset.notMem_singleton.mp (Finset.mem_compl.mp p.property)) (z p.val)

def privateMap (e : ∀ p, p ≠ c → K p ≃ J p)
    (A : ∀ p,I p → K p → ℚ) (a : ∀ p,I p) (d : Leaves c J) : ℚ :=
  ∏ p : ↥({c} : Finset P)ᶜ, A p.val (a p.val)
    ((e p.val (Finset.notMem_singleton.mp (Finset.mem_compl.mp p.property))).symm (d p))

omit [∀ p,Fintype (J p)] [∀ p,Fintype (K p)] in
theorem reconstruct (e : ∀ p, p ≠ c → K p ≃ J p) (A : ∀ p,I p → K p → ℚ)
    (a : ∀ p,I p) (z : ∀ p,K p) :
    A c (a c) (z c) * privateMap c e A a (delivery c e z) = ∏ p, A p (a p) (z p) := by
  simp only [privateMap,delivery,Equiv.symm_apply_apply]
  rw [Finset.prod_coe_sort ({c} : Finset P)ᶜ (fun p => A p (a p) (z p))]
  simpa only [Finset.prod_singleton] using
    Finset.prod_mul_prod_compl ({c} : Finset P) (fun p => A p (a p) (z p))

def hubMap (e : ∀ p, p ≠ c → K p ≃ J p)
    (L : Matrix (Leaves c J) (Label J {c}) ℚ) (A : ∀ p,I p → K p → ℚ)
    (d : (∀ p,K p) → ℚ) (i : I c) (j : J c) : ℚ :=
  ∑ z, d z * A c i (z c) * L (delivery c e z) ((row c J).symm j)

def localMap (e : ∀ p, p ≠ c → K p ≃ J p) (A : ∀ p,I p → K p → ℚ)
    (M : I c → J c → ℚ) (p : P) : I p → J p → ℚ :=
  if h : p = c then h.symm ▸ M else fun i j => A p i ((e p h).symm j)

omit [∀ p,Fintype (J p)] [∀ p,Fintype (K p)] in
theorem product_local (e : ∀ p, p ≠ c → K p ≃ J p) (A : ∀ p,I p → K p → ℚ)
    (M : I c → J c → ℚ) (a : ∀ p,I p) (b : ∀ p,J p) :
    (∏ p, localMap c e A M p (a p) (b p)) =
    M (a c) (b c) * privateMap c e A a (rest c b) := by
  rw [← Finset.prod_mul_prod_compl ({c} : Finset P),Finset.prod_singleton,
    ← Finset.prod_coe_sort ({c} : Finset P)ᶜ]
  congr 1
  · simp [localMap]
  · unfold privateMap rest
    refine Finset.prod_congr rfl fun p _ => ?_
    have h : p.val ≠ c := Finset.notMem_singleton.mp (Finset.mem_compl.mp p.property)
    simp only [localMap,dite_eq_right h]

set_option maxHeartbeats 700000 in
theorem realize (x : (∀ p,I p) → ℚ) (y : (∀ p,J p) → ℚ)
    (e : ∀ p, p ≠ c → K p ≃ J p)
    (L : Matrix (Leaves c J) (Label J {c}) ℚ) (hy : L * flatten {c} y = 1)
    (A : ∀ p,I p → K p → ℚ) (d : (∀ p,K p) → ℚ)
    (hx : ∀ a, x a = ∑ z, d z * ∏ p, A p (a p) (z p)) :
    OneStep x y := by
  refine ⟨localMap c e A (hubMap c e L A d),fun a => ?_⟩
  rw [hx]
  simp only [product_local,hubMap,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := read_label c y L hy (delivery c e z) (privateMap c e A a)
  rw [← reconstruct c e A a z, ← h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end
end Eto.Hub
