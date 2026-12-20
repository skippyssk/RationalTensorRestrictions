import Cube
import GlobalTest
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Exact extraction from a matrix with no signed left annihilator

Selecting a maximal independent set of columns preserves the integer
kernel test. Counting subset sums then shows that L copies of the
selected columns suffice. A dual family over the rationals extracts
the identity, with no bound needed on these rational coefficients.
-/

namespace Eto.Cube

open Module Submodule

variable {D : Type} [Fintype D]

private theorem annihilate_span (G : D → D → ℤ) (S : Set D)
    (v : D → ℤ) (h : ∀ y : S, ∑ x, G x y * v x = 0)
    (y : D) (hy : (fun i => (G i y : ℚ)) ∈
      span ℚ ((fun j i => (G i j : ℚ)) '' S)) :
    ∑ x, G x y * v x = 0 := by
  have hz : ∀ f ∈ span ℚ ((fun j i => (G i j : ℚ)) '' S), ∑ x, f x * (v x : ℚ) = 0 := by
    intro f hf
    induction hf using span_induction with
    | mem f hf =>
      obtain ⟨j,hj,rfl⟩ := hf
      dsimp only
      exact_mod_cast h ⟨j,hj⟩
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,hx,hy,add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,hx,mul_zero]
  exact_mod_cast hz _ hy

private theorem dual_rows {I : Type} [DecidableEq I] (w : I → D → ℚ)
    (li : LinearIndependent ℚ w) :
    ∃ H : I → D → ℚ, ∀ s t, ∑ i, H s i * w t i = if s = t then 1 else 0 := by
  choose T hT using fun s : I => ((Finsupp.lapply s).comp li.repr).exists_extend
  refine ⟨fun s i => T s (Pi.basisFun ℚ D i), fun s t => ?_⟩
  let x : span ℚ (Set.range w) := ⟨w t, subset_span (Set.mem_range_self t)⟩
  have he : T s (w t) = li.repr x s := LinearMap.congr_fun (hT s) x
  rw [li.repr_eq_single t x rfl, Finsupp.single_apply] at he
  have rep := congrArg (T s) ((Pi.basisFun ℚ D).sum_repr (w t))
  rw [map_sum, he] at rep
  simpa only [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, eq_comm] using rep

variable [DecidableEq D]

private theorem extract_copies {I : Type} [DecidableEq I] {L : ℕ}
    (G : D → D → ℤ) (col : I → D) (e : D ↪ Fin L × I) (H : I → D → ℚ)
    (hH : ∀ s t, ∑ i, H s i * (G i (col t) : ℚ) = if s = t then 1 else 0) :
    ∃ A B' : Fin L → D → D → ℚ, ∀ x y, (if x = y then (1:ℚ) else 0) =
      ∑ l, ∑ i, ∑ j, A l x i * B' l y j * (G i j : ℚ) := by
  let A (l : Fin L) (x i : D) := if l = (e x).1 then H (e x).2 i else 0
  let B' (l : Fin L) (y j : D) : ℚ :=
    if l = (e y).1 then (if j = col (e y).2 then 1 else 0) else 0
  refine ⟨A,B',fun x y => ?_⟩
  rw [Fintype.sum_eq_single (e x).1]
  · by_cases h : (e x).1 = (e y).1
    · have eq : x = y ↔ (e x).2 = (e y).2 :=
        ⟨fun hx => hx ▸ rfl,fun hy => e.injective (Prod.ext h hy)⟩
      simp only [A,B',ite_true,h, mul_ite, mul_one, mul_zero,ite_mul,zero_mul,
        Fintype.sum_ite_eq',hH,eq]
    · have hxy : x ≠ y := fun e => h (e ▸ rfl)
      simp [B',h,hxy]
  · intro l hl
    simp [A,hl]

/-- The identity is a sum of L rational two-sided images of G. -/
theorem matrix_extract (G : D → D → ℤ)
    {B : ℕ} (hG : ∀ x y, |G x y| ≤ (B : ℤ))
    {L : ℕ} (hL : 2 * Fintype.card D * B + 1 ≤ 2 ^ L)
    (hk : ∀ v : D → ℤ, (∀ x, |v x| ≤ 1) → (∀ y, ∑ x, G x y * v x = 0) → v = 0) :
    ∃ A B' : Fin L → D → D → ℚ, ∀ x y, (if x = y then (1:ℚ) else 0) =
      ∑ l, ∑ i, ∑ j, A l x i * B' l y j * (G i j : ℚ) := by
  classical
  let w (j i : D) := (G i j : ℚ)
  obtain ⟨S,_,_,sp,li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ w) (Set.empty_subset (Set.univ : Set D))
  have hb := cube_bound (fun (s : S) i => G i s.val) (fun s i => hG i s.val)
    (fun v hv hv' => hk v hv fun y => annihilate_span G S v hv' y
      (sp (Set.mem_image_of_mem w (Set.mem_univ y))))
  have size : Fintype.card D ≤ Fintype.card (Fin L × S) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_left hL _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨H,hH⟩ := dual_rows (fun s : S => w s.val) li
  exact extract_copies G Subtype.val e H hH

end Eto.Cube
