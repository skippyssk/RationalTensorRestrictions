import TreeBase

/-!
# Subtree column frames

Each matrix U factors through the corresponding flattening. This ensures
its columns lie in the original column space, which the product U B fixes
pointwise. At the root the complement and the auxiliary alphabet both
have a single labeling, so the column frame can equal the tensor itself.
-/

namespace Eto.WireTree
noncomputable section
open Eto.Incidence LinearMap

variable {D E C : Type} [Fintype D] [Fintype E] [Fintype C]

private theorem factors (M : Matrix D E ℚ) (h : M.rank ≤ Fintype.card C) :
    ∃ (A : Matrix D C ℚ) (B : Matrix C D ℚ) (G : Matrix E C ℚ),
      A * B * M = M ∧ A = M * G := by
  classical
  let f := M.mulVecLin
  have hle : Module.finrank ℚ f.range ≤ Module.finrank ℚ (C → ℚ) := by
    rw [Module.finrank_pi]
    exact h
  obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp hle
  obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective (ker_eq_bot.mpr he)
  obtain ⟨r,hr⟩ := f.range.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr f.range.injective_subtype)
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr f.surjective_rangeRestrict)
  let u := f.range.subtype ∘ₗ l
  let v := e ∘ₗ r
  refine ⟨toMatrix' u,toMatrix' v,toMatrix' (g ∘ₗ l),?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
      Matrix.toLin'_apply']
    apply LinearMap.ext
    intro x
    have sub : f.range.subtype (f.rangeRestrict x) = f x := rfl
    change f.range.subtype ((l ∘ₗ e) (r (f x))) = f x
    rw [hl, ← sub]
    change f.range.subtype ((r ∘ₗ f.range.subtype) (f.rangeRestrict x)) = _
    rw [hr]
    rfl
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
      Matrix.toLin'_apply']
    apply LinearMap.ext
    intro x
    change f.range.subtype (l x) = f.range.subtype ((f.rangeRestrict ∘ₗ g) (l x))
    rw [hg]
    rfl

private theorem one_column [Subsingleton E] (M : Matrix D E ℚ)
    (h : M.rank ≤ Fintype.card C) (hc : Fintype.card C = 1) :
    ∃ (A : Matrix D C ℚ) (B : Matrix C D ℚ) (G : Matrix E C ℚ),
      A * B * M = M ∧ A = M * G ∧ ∀ i j, ∑ k, A i k = M i j := by
  classical
  obtain ⟨U,B,G,fix,cols⟩ := factors M h
  let L : Matrix E C ℚ := Matrix.of fun _ _ => 1
  let R : Matrix C E ℚ := Matrix.of fun _ _ => 1
  have inv : L * R = 1 := by
    ext i j
    simp [L,R,Matrix.mul_apply,Matrix.one_apply,Subsingleton.elim i j,hc]
  refine ⟨M * L,R * (G * B),L,?_,rfl,?_⟩
  · rw [Matrix.mul_assoc M L, ← Matrix.mul_assoc L, inv, Matrix.one_mul,
      ← Matrix.mul_assoc M, ← cols,fix]
  · intro i j
    let : Unique E := ⟨⟨j⟩,fun a => Subsingleton.elim a j⟩
    simp [Matrix.mul_apply,L,hc]
    rfl

variable {P : Type} [Fintype P] [DecidableEq P] {I : P → Type} [∀p,Fintype (I p)]

structure Frame (R : Scheme P) (x : (∀ p,I p) → ℚ) (K : P → Type)
    [∀ p,Fintype (K p)] where
  U : ∀ p, Label I (R.below p) → K p → ℚ
  B : ∀ p, K p → Label I (R.below p) → ℚ
  project : ∀ p, Matrix.of (U p) * Matrix.of (B p) * flatten (R.below p) x =
    flatten (R.below p) x
  columns : ∀ p, ∃ D : Matrix (Label I (R.below p)ᶜ) (K p) ℚ,
    Matrix.of (U p) = flatten (R.below p) x * D
  root : ∀ a : ∀ p,I p, ∑ k, U R.root (fun p => a p.val) k = x a

theorem frame (R : Scheme P) (K : P → Type) [∀ p,Fintype (K p)]
    (x : (∀ p,I p) → ℚ) (hr : Fintype.card (K R.root) = 1)
    (h : ∀ p, (flatten (R.below p) x).rank ≤ Fintype.card (K p)) :
    Nonempty (Frame R x K) := by
  have data (p : P) :
      ∃ (U : Matrix (Label I (R.below p)) (K p) ℚ)
        (B : Matrix (K p) (Label I (R.below p)) ℚ)
        (G : Matrix (Label I (R.below p)ᶜ) (K p) ℚ),
        U * B * flatten (R.below p) x = flatten (R.below p) x ∧
        U = flatten (R.below p) x * G ∧
        (p = R.root → ∀ a : ∀ q,I q, ∑ k, U (fun q => a q.val) k = x a) := by
    by_cases hp : p = R.root
    · subst p
      have : Subsingleton (Label I (R.below R.root)ᶜ) := by
        constructor
        intro a b
        funext i
        have incl (q : P) : q ∈ R.below R.root := by rw [R.top]; exact Finset.mem_univ q
        exact ((Finset.mem_compl.mp i.property) (incl i.val)).elim
      obtain ⟨U,B,G,fix,cols,norm⟩ := one_column _ (h R.root) hr
      refine ⟨U,B,G,fix,cols,fun _ a => ?_⟩
      exact (norm _ (fun i => a i.val)).trans (flatten_entry _ x a)
    obtain ⟨U,B,G,fix,cols⟩ := factors _ (h p)
    exact ⟨U,B,G,fix,cols,fun he => (hp he).elim⟩
  choose U B G fix cols norm using data
  exact ⟨⟨U,B,fix,fun p => ⟨G p,cols p⟩,norm _ rfl⟩⟩

end
end Eto.WireTree

#print axioms Eto.WireTree.frame
