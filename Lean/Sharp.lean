import Region
import DiagonalLoss
import ExactOne

/-! # The price of duplicating a coordinate is attained by a product tensor -/
namespace Eto.Incidence
open scoped Classical
open Eto.Support Eto.Joint Eto.Gibbs
noncomputable section

theorem independent_change {U V : Type} [Fintype U] [Fintype V]
    (e : U ≃ V) (b : V → V → ℤ)
    (h : LinearIndependent ℚ (fun i x => (b i x : ℚ))) :
    LinearIndependent ℚ (fun i x => (b (e i) (e x) : ℚ)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  suffices c (e.symm (e i)) = 0 by simpa using this
  apply h (fun j => c (e.symm j)) _ (e i)
  funext z
  rw [← Equiv.sum_comp e]
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,e.symm_apply_apply,
    e.apply_symm_apply] using congrFun hc (e.symm z)

variable {P : Type} [Fintype P] [DecidableEq P] {I : P → Type}
    [∀ p,Nonempty (I p)] {n : ℕ}

def keep (U : Finset P) (outside : ∀ p, p ∉ U → Subsingleton (I p)) :
    Grid I n ≃ (Fin n → Label I U) :=
  Equiv.ofBijective (restrictWord U) (by
    constructor
    · intro x y eq
      funext p i
      by_cases hp : p ∈ U
      · exact congrFun (congrFun eq i) ⟨p,hp⟩
      exact (outside p hp).elim _ _
    · intro d
      exact ⟨_,split_left U d (Classical.arbitrary _)⟩)

variable [∀ p, Fintype (I p)] (S : Bool → Finset P)

/-- The only nontrivial alphabets are on shared sites. Each group can
have its own private sites, so this applies to {A,B} and {B,C}. -/
theorem attain (outside : ∀ g p, p ∉ S g → Subsingleton (I p)) (b : RowList S I n)
    (li : ∀ g, LinearIndependent ℚ (fun i x => (b g i x : ℚ))) :
    ∃ h, Law h (fun e => score S (fun _ => 1) b e ≠ 0) ∧
      H h (fun e => e true) = n * penalty S I true := by
  let E (g) := keep (n := n) (S g) (outside g)
  let B (g) := fun i x => b g (E g i) (E g x)
  have hi (g) : LinearIndependent ℚ (fun i x => (B g i x : ℚ)) :=
    independent_change (E g) (b g) (li g)
  have cover (i : GroupWord S I n true) :
      ∃ e : ∀ g, GroupWord S I n g, e true = i ∧ score S (fun _ => 1) b e ≠ 0 := by
    obtain ⟨k,hk⟩ := Loss.row_pairing (B true) (B false) (hi true) (hi false) ((E true).symm i)
    let e : ∀ g, GroupWord S I n g := fun g => E g (if g then (E true).symm i else k)
    refine ⟨e,(E true).apply_symm_apply i,?_⟩
    simp only [score,Overlap.joint,Fintype.prod_bool,entry,Finset.prod_const_one,mul_one]
    exact hk
  obtain ⟨h,hh,eq⟩ := Loss.row_entropy (fun e : ∀ g, GroupWord S I n g => e true)
    (fun e => score S (fun _ => 1) b e ≠ 0) cover
  have out (p) (hp : p ∉ boundary S true) : Subsingleton (I p) := by
    by_cases ha : p ∈ S true
    · exact outside false p (fun hb => hp (overlaps S (by decide : false ≠ true) ha hb))
    exact outside true p ha
  have eqv := (E true).symm.trans (keep (n := n) (boundary S true) out)
  refine ⟨h,hh,eq.trans ?_⟩
  rw [Fintype.card_congr eqv,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  rfl

omit [∀ p,Nonempty (I p)] [∀ p,Fintype (I p)] in
theorem ones : OneStep (fun _ : (∀ p, I p) => 1) (fun _ : (P → Unit) => 1) :=
  ⟨fun _ _ _ => 1,by intro a; simp⟩

theorem cost_required (outside : ∀ g p, p ∉ S g → Subsingleton (I p)) (b : RowList S I n)
    (li : ∀ g, LinearIndependent ℚ (fun i x => (b g i x : ℚ)))
    (K : (∀ g, GroupWord S I n g) → (P → Unit) → ℝ) (E : Bool → ℝ)
    (hw : Witness (fun e => score S (fun _ => 1) b e ≠ 0) (fun _ => True)
      (fun g e => e g) (fun g a (p : ↥(S g)) => a p.val) K n E) :
    n * penalty S I true ≤ E true := by
  obtain ⟨h,hh,eq⟩ := attain S outside b li
  have tot := (hw.1.law hh).2.1
  have zero : H (push K h) (fun a (p : ↥(S true)) => a p.val) = 0 := by
    simp only [Fintype.sum_unique] at tot
    simp [H,entropy,marg,tot]
  have bound := hw.bound hh true
  rw [eq,zero,mul_zero,zero_add] at bound
  exact bound

end
end Eto.Incidence
