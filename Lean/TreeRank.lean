import TreeBase

/-! The flattening across a rooted subtree factors through its entering port. -/
namespace Eto.WireTree
open Eto.Incidence
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] {K : P → Type}

private theorem down (R : Scheme P) (p i j : P)
    (hi : i ∈ R.below p) (hj : j ∈ R.kids i) : j ∈ R.below p := by
  by_cases he : i = p
  · subst i
    exact R.sub _ _ hj (R.self _)
  obtain ⟨q,hq,hi'⟩ := R.cover p i hi he
  exact R.sub _ _ hq (down R q i j hi' hj)
termination_by (R.below p).card
decreasing_by
  exact Finset.card_lt_card ⟨R.sub _ _ hq,fun back => R.avoid _ _ hq (back (R.self p))⟩

private def coherent (R : Scheme P) (x : ∀ i, Port R K i) : Prop :=
  ∀ i, ∀ j : ↥(R.kids i), (x i).2 j = (x j.val).1

variable [DecidableEq P]

private def extend (R : Scheme P) (p : P) (S : Finset P)
    (a : Label (Port R K) S) (k : K p) : Prop :=
  ∃ x : ∀ i, Port R K i, coherent R x ∧ (x p).1 = k ∧ ∀ i : ↥S, x i.val = a i

private theorem combine (R : Scheme P) (p : P) (x : ∀ i, Port R K i)
    (left : extend R p (R.below p) (fun i => x i.val) (x p).1)
    (right : extend R p (R.below p)ᶜ (fun i => x i.val) (x p).1) :
    coherent R x := by
  obtain ⟨y,hy,_,ey⟩ := left
  obtain ⟨z,hz,hp,ez⟩ := right
  intro i j
  by_cases hi : i ∈ R.below p
  · have ei : y i = x i := ey ⟨i,hi⟩
    have ej : y j.val = x j.val := ey ⟨_,down R p i _ hi j.property⟩
    rw [← ei, ← ej]
    exact hy i j
  · have ei : z i = x i := ez ⟨i,Finset.mem_compl.mpr hi⟩
    rw [← ei, hz i j]
    by_cases hj : j.val ∈ R.below p
    · rw [R.incoming p i _ j.property hi hj]
      exact hp
    have ej : z j.val = x j.val := ez ⟨_,Finset.mem_compl.mpr hj⟩
    rw [ej]

theorem rank_le (R : Scheme P) (K : P → Type) [∀ p, Fintype (K p)] (p : P) :
    (flatten (R.below p) (net R K)).rank ≤ Fintype.card (K p) := by
  let L : Matrix (Label (Port R K) (R.below p)) (K p) ℚ :=
    Matrix.of fun a k =>
      if (a ⟨p,R.self p⟩).1 = k then if extend R p (R.below p) a k then 1 else 0 else 0
  let B : Matrix (K p) (Label (Port R K) (R.below p)ᶜ) ℚ :=
    Matrix.of fun k b => if extend R p (R.below p)ᶜ b k then 1 else 0
  have entry (x : ∀ i, Port R K i) :
      (L * B) (fun i => x i.val) (fun i => x i.val) = net R K x := by
    rw [Matrix.mul_apply]
    simp only [L,B,Matrix.of_apply,ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq]
    by_cases hx : coherent R x
    · have yes (S : Finset P) : extend R p S (fun i => x i.val) (x p).1 :=
        ⟨x,hx,rfl,fun _ => rfl⟩
      simp [yes,net,show ∀ i, ∀ j : ↥(R.kids i), (x i).2 j = (x j.val).1 from hx]
    unfold coherent at hx
    rw [net,ite_eq_right hx]
    split
    · rename_i left
      exact ite_eq_right fun right => hx (combine R p x left right)
    rfl
  have eq : L * B = flatten (R.below p) (net R K) := by
    ext a b
    let c := pairIndex (sides (Port R K) (R.below p)) (a,b)
    let x := joinSites (Port R K) (R.below p) c
    have id := (joinSites (Port R K) (R.below p)).symm_apply_apply c
    have ea : (fun i : ↥(R.below p) => x i.val) = a :=
      congrArg (fun d => d true) id
    have eb : (fun i : ↥(R.below p)ᶜ => x i.val) = b :=
      congrArg (fun d => d false) id
    rw [← ea,← eb,entry,flatten_entry]
  rw [← eq]
  exact (Matrix.rank_mul_le_left L B).trans L.rank_le_card_width

end
end Eto.WireTree

#print axioms Eto.WireTree.rank_le
