import TreeFrame

/-! # Subtree projections fix every column at the parent

A fiber of a parent column, with just one child label varying, is a
linear combination of columns of the child flattening.
-/
namespace Eto.WireTree
open Eto.Incidence
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {R : Scheme P}
    {I K : P → Type} {x : (∀ p,I p) → ℚ}

theorem slice (x : (∀ p,I p) → ℚ) {S V : Finset P} (sub : S ⊆ V)
    (d₀ : Label I S) (r : Label I S → Label I V)
    (inside : ∀ d j, r d ⟨j.val,sub j.property⟩ = d j)
    (outside : ∀ d (i : ↥V), i.val ∉ S → r d i = r d₀ i)
    (z : Label I Vᶜ) :
    ∃ w : Label I Sᶜ, ∀ d, flatten V x (r d) z = flatten S x d w := by
  let e := (pairIndex (sides I V)).trans (joinSites I V)
  let a (d) := e (r d,z)
  have lhs (d) : (fun p : ↥V => a d p.val) = r d :=
    congrArg Prod.fst (e.symm_apply_apply (r d,z))
  have rhs (d) : (fun p : ↥Vᶜ => a d p.val) = z :=
    congrArg Prod.snd (e.symm_apply_apply (r d,z))
  refine ⟨fun p => a d₀ p.val,fun d => ?_⟩
  have ds : (fun p : ↥S => a d p.val) = d := by
    funext p
    exact (congrFun (lhs d) ⟨p.val,sub p.property⟩).trans (inside d p)
  have ws : (fun p : ↥Sᶜ => a d p.val) = (fun p : ↥Sᶜ => a d₀ p.val) := by
    funext p
    by_cases hp : p.val ∈ V
    · exact (congrFun (lhs d) ⟨p.val,hp⟩).trans ((outside d ⟨p.val,hp⟩
        (Finset.mem_compl.mp p.property)).trans (congrFun (lhs d₀) ⟨p.val,hp⟩).symm)
    exact congrFun ((rhs d).trans (rhs d₀).symm) ⟨p.val,Finset.mem_compl.mpr hp⟩
  have L := flatten_entry V x (a d)
  have H := flatten_entry S x (a d)
  rw [lhs,rhs] at L
  rw [ds,ws] at H
  exact L.trans H.symm

variable [∀ p,Fintype (I p)] [∀ p,Fintype (K p)]

theorem Frame.slice (F : Frame R x K) (p q : P) (h : q ∈ R.kids p)
    (d₀ : Label I (R.below q)) (r : Label I (R.below q) → Label I (R.below p))
    (inside : ∀ d j, r d ⟨j.val,R.sub p q h j.property⟩ = d j)
    (outside : ∀ d (i : ↥(R.below p)), i.val ∉ R.below q → r d i = r d₀ i)
    (k : K p) :
    F.U p (r d₀) k = ∑ d, F.U p (r d) k * ∑ j, F.U q d₀ j * F.B q j d := by
  obtain ⟨D,he⟩ := F.columns p
  let M := Matrix.of (F.U q) * Matrix.of (F.B q)
  have step (z : Label I (R.below p)ᶜ) :
      flatten (R.below p) x (r d₀) z =
      ∑ d, M d₀ d * flatten (R.below p) x (r d) z := by
    obtain ⟨w,hw⟩ := WireTree.slice x (R.sub p q h) d₀ r inside outside z
    have hfix := congrArg (fun A => A d₀ w) (F.project q).symm
    simp only [hw]
    exact hfix
  have col (d) : F.U p (r d) k = ∑ z, flatten (R.below p) x (r d) z * D z k :=
    congrArg (fun A => A (r d) k) he
  simp only [col]
  conv_lhs => simp only [step,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [M,Matrix.mul_apply,Matrix.of_apply]
  ring

end
end Eto.WireTree
