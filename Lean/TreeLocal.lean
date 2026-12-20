import TreeSlice
import TreeSplit
import Tucker

/-! # Simultaneous projection on the child subtrees -/
namespace Eto.WireTree
open Eto.Incidence Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {R : Scheme P}
    {I K : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (K p)]
    {x : (∀ p,I p) → ℚ} (F : Frame R x K)

/-- The local matrix has one physical index and one index for each incident wire. -/
def Frame.localMap (p : P) (i : I p) (v : Port R K p) : ℚ :=
  ∑ d : Forest R I p, F.U p (joinChild R I p i d) v.1 *
    ∏ q : ↥(R.kids p), F.B q.val (v.2 q) (d q)

theorem Frame.child (p : P) (i : I p) (k : K p) (q : ↥(R.kids p))
    (a : Forest R I p) :
    F.U p (joinChild R I p i a) k =
      ∑ d, F.U p (joinChild R I p i (Function.update a q d)) k *
        ∑ j, F.U q.val (a q) j * F.B q.val j d := by
  let r (d) := joinChild R I p i (Function.update a q d)
  have inside (d : Label I (R.below q.val)) (j : ↥(R.below q.val)) :
      r d ⟨j.val,R.sub p q.val q.property j.property⟩ = d j := by
    simp only [r,joinChild_below,Function.update_self]
  have outside (d : Label I (R.below q.val)) (j : ↥(R.below p)) (hj : j.val ∉ R.below q.val) :
      r d j = r (a q) j := by
    rcases j with ⟨j,m⟩
    by_cases he : j = p
    · subst j
      simp only [r,joinChild_self]
    obtain ⟨t,ht,hj'⟩ := R.cover p j m he
    let u : ↥(R.kids p) := ⟨t,ht⟩
    have hu : u ≠ q := by
      intro h
      apply hj
      rw [← h]
      exact hj'
    unfold r
    rw [joinChild_below R I p i _ u ⟨j,hj'⟩,joinChild_below R I p i _ u ⟨j,hj'⟩,
      Function.update_of_ne hu, Function.update_of_ne hu]
  simpa only [r,Function.update_eq_self] using
    F.slice p q.val q.property (a q) r inside outside k

set_option maxHeartbeats 1000000 in
theorem Frame.expand (p : P) (i : I p) (k : K p) (a : Forest R I p) :
    F.U p (joinChild R I p i a) k =
      ∑ z : Label K (R.kids p), F.localMap p i (k,z) *
        ∏ q : ↥(R.kids p), F.U q.val (a q) (z q) := by
  let t (d : Forest R I p) := F.U p (joinChild R I p i d) k
  let L := fun (q : ↥(R.kids p)) (v w : Label I (R.below q.val)) =>
    ∑ j, F.U q.val v j * F.B q.val j w
  have eq := all_project (I := fun q : ↥(R.kids p) => Label I (R.below q.val))
    t L (F.child p i k) a
  refine eq.trans ?_
  simp only [L,t,Frame.localMap,Fintype.prod_sum,prod_mul_distrib,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun d _ =>
    (congrArg (F.U p (joinChild R I p i d) k * ·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm

theorem Frame.recurrence (a : ∀ p,I p) (p : P) (k : K p) :
    F.U p (fun i => a i.val) k =
      ∑ z : Label K (R.kids p), F.localMap p (a p) (k,z) *
        ∏ q : ↥(R.kids p), F.U q.val (fun i => a i.val) (z q) := by
  have e := F.expand p (a p) k (fun _ j => a j.val)
  rw [joinChild_split R I p (fun j => a j.val)] at e
  exact e

end
end Eto.WireTree
