import TreeBase

/-! # Split and reassemble an assignment on a subtree -/
namespace Eto.WireTree
open Eto.Incidence
noncomputable section
variable {P : Type} [Fintype P] (R : Scheme P)

abbrev Branch (p : P) := Σ q : ↥(R.kids p), ↥(R.below q.val)

private def index (p : P) : Unit ⊕ Branch R p → ↥(R.below p)
  | .inl _ => ⟨p,R.self p⟩
  | .inr ⟨q,i⟩ => ⟨i.val,R.sub p q.val q.property i.property⟩

def partition (p : P) : Unit ⊕ Branch R p ≃ ↥(R.below p) :=
  Equiv.ofBijective (index R p) (by
    constructor
    · rintro (a | ⟨q,i⟩) (b | ⟨r,j⟩) h
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · have e : p = j.val := congrArg Subtype.val h
        exact (R.avoid p r.val r.property
          (Eq.mpr (congrArg (fun x => x ∈ R.below r.val) e) j.property)).elim
      · have e : i.val = p := congrArg Subtype.val h
        exact (R.avoid p q.val q.property
          (Eq.mp (congrArg (fun x => x ∈ R.below q.val) e) i.property)).elim
      · have e : i.val = j.val := congrArg Subtype.val h
        have eq : q = r := by
          by_contra ne
          have d := R.apart p q.val r.val q.property r.property (mt Subtype.ext ne)
          exact Finset.disjoint_left.mp d i.property (e.symm ▸ j.property)
        subst r
        rw [show i = j from Subtype.ext e]
    · intro i
      by_cases e : i.val = p
      · exact ⟨.inl (),Subtype.ext e.symm⟩
      obtain ⟨q,hq,h⟩ := R.cover p i.val i.property e
      exact ⟨.inr ⟨⟨q,hq⟩,⟨i.val,h⟩⟩,rfl⟩)

abbrev Forest (K : P → Type) (p : P) :=
  ∀ q : ↥(R.kids p), Label K (R.below q.val)

def splitLabels (K : P → Type) (p : P) :
    Label K (R.below p) ≃ K p × Forest R K p :=
  (Equiv.piCongrLeft (fun i : ↥(R.below p) => K i.val) (partition R p)).symm |>.trans
    ((Equiv.sumPiEquivProdPi (fun j => K (partition R p j).val)).trans
      (Equiv.prodCongr (Equiv.piUnique (fun _ : Unit => K p))
        (Equiv.piCurry (fun (q : ↥(R.kids p)) (i : ↥(R.below q.val)) => K i.val))))

variable (I : P → Type) (p : P) (i : I p)
    (d : ∀ q : ↥(R.kids p), Label I (R.below q.val))

def joinChild : Label I (R.below p) := (splitLabels R I p).symm (i,d)

@[simp] theorem joinChild_self :
    joinChild R I p i d ⟨p,R.self p⟩ = i :=
  congrArg Prod.fst ((splitLabels R I p).apply_symm_apply (i,d))

@[simp] theorem joinChild_below (q : ↥(R.kids p)) (j : ↥(R.below q.val)) :
    joinChild R I p i d ⟨j.val,R.sub p q.val q.property j.property⟩ = d q j :=
  congrArg (fun a : I p × Forest R I p => a.2 q j)
    ((splitLabels R I p).apply_symm_apply (i,d))

theorem joinChild_split (z : Label I (R.below p)) :
    joinChild R I p (z ⟨p,R.self p⟩)
      (fun q j => z ⟨j.val,R.sub p q.val q.property j.property⟩) = z :=
  (splitLabels R I p).symm_apply_apply z

end
end Eto.WireTree
