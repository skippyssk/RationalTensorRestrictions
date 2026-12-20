import FieldBudget

/-!
# Projection of unrestricted witnesses

The same rational functional handles both error terms and every summand.
All coordinates come from the same integral basis, independent of n.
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


private theorem mix {W X Y : Type} [Fintype W] [Fintype Y]
    (d : W → ℚ) (f : W → X × Y → ℚ) (v : Y → ℚ) (x : X) :
    applyK (fun p => ∑ i, d i * f i p) v x =
      ∑ i, d i * applyK (f i) v x := by
  simp only [applyK_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem projected_identity (B : Module.Basis ι ℚ K) (π : K →ₗ[ℚ] ℚ) (hone : π 1 = 1)
    {W : Type} [Fintype W] (d : W → ℕ) (k : W → K) (M : W → KMatrix K I J n)
    (t : (∀ p,I p) → ℤ) (u : (∀ p,J p) → ℤ) (x : Words I n) {E : K}
    (h : ((∏ j, t (x j) : ℤ) : K) = (∑ i, (k i / 2^(d i)) * evalK u (M i) x) + E) :
    tpow (fun y => (t y : ℚ)) n x -
      applyK (fun w => ∑ i : W × ι × (P → ι),
        coefficient B π (k i.1) (d i.1) i.2 * kernel B (M i.1) i.2.2 w)
          (tpow (fun j => (u j : ℚ)) n) x = π E := by
  have rat (b : ℤ) : π (b : K) = (b : ℚ) := by
    simpa [Algebra.smul_def, hone] using π.map_smul (b : ℚ) (1 : K)
  simp only [← cast_tpow t n, tpow_apply t]
  rw [← rat, h, map_add, map_sum]
  rw [mix (fun i : W × ι × (P → ι) => coefficient B π (k i.1) (d i.1) i.2)
    (fun i => kernel B (M i.1) i.2.2), Fintype.sum_prod_type]
  simp_rw [project_term B π]
  exact add_sub_cancel_left _ _

end
end Eto.Field

namespace Eto
open Eto.Field
variable {K : Type} [Field K] [NumberField K]
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
variable {I J : P → Type} [∀ p, Fintype (J p)]
variable {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}

/-- A number-field solution to the global tests already suffices for
the native rational comparison, even if all maps and errors use K. -/
theorem GlobalTest.comparison (h : GlobalTest K t u) :
    Comparison (cart I) (fun i => (t i : ℚ)) (cart J) (fun j => (u j : ℚ)) := by
  classical
  obtain ⟨ι,fin,B,π,C,_,hB,hZ,hA,one,pZ,pA⟩ := Field.coordinates K
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt C one_lt_two
  have short {s : ℕ} {v : K} (hv : KBound s v) (i : ι) :
      Modular.Small (a+s) (B.repr v i) :=
    coord_small ha.le (hZ v hv.1 i) (hA v _ (by positivity) hv.2 i)
  obtain ⟨b,hb⟩ := fixed_size (P := P) B π hB pZ
  intro c hc
  obtain ⟨ε,hε,space⟩ := room (ι × (P → ι)) hc
  obtain ⟨H,ev⟩ := h (c+a) ε (by omega) hε
  refine ⟨2*a+b+3*H,?_⟩
  filter_upwards [ev, space, eventually_ge_atTop 1] with n hN spaceN hn
  obtain ⟨W,wfin,d,k,M,count,hd,hk,hm,err⟩ := hN
  let F := fun (i : W × ι × (P → ι)) (w : Words I n × Words J n) =>
    coefficient B π (k i.1) (d i.1) i.2 * kernel B (M i.1) i.2.2 w
  refine ⟨fun w => ∑ i, F i w, ⟨_,_,F,spaceN W count,?_,fun _ => rfl⟩,?_⟩
  · intro i
    exact term_pure B π hn i.2 (hb i.2) (hd i.1) (short (hk i.1) _)
      (fun p r s => short (hm i.1 p r s) _)
  · intro x
    obtain ⟨z,l,hz,eq,hl⟩ := err x
    rw [add_assoc] at eq
    rw [projected_identity B π one d k M t u x eq]
    exact projected_error π pZ pA ha.le hn hz hl

end Eto
