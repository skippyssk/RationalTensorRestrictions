import GlobalTest

/-!
# Expanding one term over a number field

For a fixed integral basis and a rational linear projection, one term
expands to a fixed number of rational terms. There is one basis label
per site, plus a label for the numerator. The projection is applied
only after all the field factors have been multiplied.
-/

open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.RankCircuits
open Filter
namespace Eto.Field
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {P ι : Type} [Fintype P] [DecidableEq P] [Fintype ι]
variable {I J : P → Type} [∀ p, Fintype (J p)] {n : ℕ}

variable (B : Module.Basis ι ℚ K) (π : K →ₗ[ℚ] ℚ)

def structureEntry (g : ι × (P → ι)) : ℚ :=
  π (B g.1 * ∏ p, B (g.2 p))

def coefficient (k : K) (d : ℕ) (g : ι × (P → ι)) : ℚ :=
  (B.repr k g.1 * structureEntry B π g) / 2^d

def kernel (M : KMatrix K I J n) (g : P → ι) (w : Words I n × Words J n) : ℚ :=
  ∏ p, B.repr (M p (fun i => w.1 i p) (fun i => w.2 i p)) (g p)

private theorem expand_sites (v : P → K) :
    ∏ p, v p = ∑ g : P → ι, (∏ p, B.repr (v p) (g p)) • ∏ p, B (g p) := by
  calc
    _ = ∏ p, ∑ j, B.repr (v p) j • B j := by simp only [B.sum_repr]
    _ = _ := by
      rw [Fintype.prod_sum]
      simp only [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

theorem project_product (k : K) (v : P → K) :
    π (k * ∏ p, v p) = ∑ g : ι × (P → ι),
      (B.repr k g.1 * structureEntry B π g) * ∏ p, B.repr (v p) (g.2 p) := by
  conv_lhs =>
    arg 2
    lhs
    rw [← B.sum_repr k]
  rw [expand_sites B v, Fintype.sum_prod_type, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold structureEntry
  ring

private theorem scale (b : ℤ) (d : ℕ) (k v : K) :
    π ((k / 2^d) * ((b : K) * v)) = ((b : ℚ) / 2^d) * π (k * v) := by
  conv_rhs => rw [← smul_eq_mul]
  rw [← map_smul]
  congr 1
  simp only [Algebra.smul_def, map_div₀, map_ofNat, map_pow, map_intCast]
  ring

theorem project_term (k : K) (d : ℕ) (u : (∀ p,J p) → ℤ) (M : KMatrix K I J n)
    (x : Words I n) :
    π ((k / 2^d) * evalK u M x) =
      ∑ g : ι × (P → ι), coefficient B π k d g *
        applyK (kernel B M g.2) (tpow (fun j => (u j : ℚ)) n) x := by
  simp only [evalK, Finset.mul_sum, map_sum, scale, project_product B π, applyK_eq,
    ← cast_tpow, tpow_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  unfold coefficient kernel
  ring

end
end Eto.Field
