import Coded

/-! The entropy assertion is invariant under independent permutations
or changes of index type at each site. -/
namespace Eto.Support
noncomputable section
open scoped Classical
open Filter Eto.Gibbs
variable {P : Type} [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)] [∀ p, Fintype (A p)]
variable {n : ℕ}

private theorem entropy_relabel {X Z D F : Type}
    [Fintype X] [Fintype Z] [Fintype D] [Fintype F] (E : X ≃ Z) (e : D ≃ F)
    (a : X → D) (b : Z → F) (comm : ∀ x, b (E x) = e (a x)) (h : X → ℝ) :
    entropy (marg h a) = entropy (marg (h ∘ E.symm) b) := by
  have eq (d : D) : marg h a d = marg (h ∘ E.symm) b (e d) := by
    simp only [marg, Finset.sum_filter]
    refine Fintype.sum_equiv E _ _ fun x => ?_
    simp [comm]
  unfold entropy
  exact Fintype.sum_equiv e _ _ (fun i => by rw [eq])

theorem Upper.relabel (e : ∀ p,I p ≃ J p) {θ : P → ℝ} {R : ℝ}
    {live : (∀ p,J p) → Prop} (h : Upper θ live R) :
    Upper θ (fun x => live (Equiv.piCongrRight e x)) R := by
  intro m hm sm hl
  let E := Equiv.piCongrRight e
  have h' := h (m ∘ E.symm) (fun y => hm _) ((E.symm.sum_comp m).trans sm)
    (fun y h => by simpa only [E,Equiv.apply_symm_apply] using hl (E.symm y) h)
  refine le_trans (le_of_eq ?_) h'
  refine Finset.sum_congr rfl fun p _ => congrArg (θ p * ·) ?_
  exact entropy_relabel E (e p) (fun x => x p) (fun y => y p) (fun _ => rfl) m

theorem basis_relabel {X Z : Type} (e : X ≃ Z) {V : Z → Z → ℂ}
    (hV : LinearIndependent ℂ V) :
    LinearIndependent ℂ (fun i x => V (e i) (e x)) := by
  let f := LinearEquiv.funCongrLeft ℂ ℂ e
  exact (hV.comp e e.injective).map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)

end
end Eto.Support
