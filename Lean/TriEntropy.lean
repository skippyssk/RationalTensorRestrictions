import DiagonalLoss

/-! # One probability law can saturate two overlapping projections -/
namespace Eto.Triangle
open scoped Classical
open Eto.Gibbs Eto.Joint
noncomputable section

variable {X D R W : Type} [Fintype X] [Fintype D] [Nonempty D]
    [Fintype R] [Fintype W]

theorem two_views (f : D → X) (s : X → Prop) (hs : ∀ i, s (f i))
    (g : X → R) (k : X → W) (hg : Function.Injective (g ∘ f))
    (hk : Function.Injective (k ∘ f)) :
    ∃ h, Law h s ∧ H h g = Real.log (Fintype.card D : ℝ) ∧
      H h k = Real.log (Fintype.card D : ℝ) := by
  have hi : Function.Injective f := hg.of_comp
  let r := Function.invFun f
  have hr : ∀ i, r (f i) = i := Function.leftInverse_invFun hi
  obtain ⟨h,hh,he⟩ := Loss.row_entropy r (fun x => x ∈ Set.range f)
    (fun i => ⟨f i,hr i,⟨i,rfl⟩⟩)
  have lift (x) (hx : h x ≠ 0) : f (r x) = x := by
    obtain ⟨i,rfl⟩ := hh.2.2 x hx
    rw [hr]
  have eq {V : Type} [Fintype V] (a : X → V) (ha : Function.Injective (a ∘ f)) :
      H h a = Real.log (Fintype.card D : ℝ) := by
    rw [← he]
    apply le_antisymm
    · apply entropy_proj h a r hh.1 hh.2.1
      intro x y hx hy hxy
      exact congrArg a ((lift x hx).symm.trans ((congrArg f hxy).trans (lift y hy)))
    apply entropy_proj h r a hh.1 hh.2.1
    intro x y hx hy hxy
    exact ha (by simp only [Function.comp_apply,lift x hx,lift y hy,hxy])
  refine ⟨h,⟨hh.1,hh.2.1,fun x hx => ?_⟩,eq g hg,eq k hk⟩
  exact (lift x hx) ▸ hs (r x)

theorem entropy_cap (h : X → ℝ) {s : X → Prop} (hh : Law h s) (d : X → D) :
    H h d ≤ Real.log (Fintype.card D : ℝ) := by
  have a : 0 < (Fintype.card D : ℝ) := by positivity
  apply (marginal (fun _ : D => (Fintype.card D : ℝ)⁻¹) d h
    (fun _ => by positivity) (by simp [a.ne']) hh.1 hh.2.1 (fun _ _ => by positivity)).trans
  simp only [Real.log_inv,neg_neg,← Finset.sum_mul,hh.2.1,one_mul,le_refl]

abbrev Triple (T : Type) := T × T × T

def ab {T : Type} (x : Triple T) := (x.1,x.2.1)
def bc {T : Type} (x : Triple T) := x.2
def live {T : Type} (t : T → T → T → ℚ) (x : Triple T) : Prop :=
  t x.1 x.2.1 x.2.2 ≠ 0

variable {T : Type} [Fintype T] [Nonempty T]

theorem two_pairs (t : T → T → T → ℚ)
    (w : ∀ b, ∃ (f g : D → T), Function.Injective f ∧ Function.Injective g ∧
        ∀ i, t (f i) b (g i) ≠ 0) :
    ∃ h, Law h (live t) ∧ H h ab = Real.log (Fintype.card (T × D) : ℝ) ∧
      H h bc = Real.log (Fintype.card (T × D) : ℝ) := by
  choose f g hf hg ht using w
  let code : T × D → Triple T := fun x => (f x.1 x.2,x.1,g x.1 x.2)
  refine two_views code _ (fun _ => ht _ _) ab bc ?_ ?_
  · rintro ⟨b,i⟩ ⟨d,j⟩ he
    obtain ⟨e,rfl⟩ := Prod.mk.inj he
    exact congrArg (Prod.mk b) (hf b e)
  rintro ⟨b,i⟩ ⟨d,j⟩ he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  exact congrArg (Prod.mk b) (hg b e)

theorem diagonal_cap (h : Triple T → ℝ)
    (hh : Law h (fun x => x.1 = x.2.1 ∧ x.2.1 = x.2.2)) (g : Triple T → R) :
    H h g ≤ Real.log (Fintype.card T : ℝ) := by
  apply le_trans _ (entropy_cap h hh (fun x => x.2.1))
  apply entropy_proj _ _ _ hh.1 hh.2.1
  intro x y hx hy e
  obtain ⟨a,b⟩ := hh.2.2 x hx
  obtain ⟨c,d⟩ := hh.2.2 y hy
  exact congrArg g (Prod.ext (a.trans (e.trans c.symm)) (Prod.ext e (b.symm.trans (e.trans d))))

end
end Eto.Triangle
