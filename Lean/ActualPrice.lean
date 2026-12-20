/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import OAI.NumberTheory.Transcendence.TensorRate.FullWidth
import OAI.NumberTheory.Transcendence.TensorRate.Modular

/-!
From finite-menu prices to scaled points. The zero supply is dealt with
directly using the dual test on the unit. The direct-sum law for positive
width comes from the source theorem Full.isPoint.
-/

open Filter
open scoped Pointwise
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
noncomputable section

variable {K P : Type} [Field K]

private lemma zero_word {A : Alpha K P} (hA : A ⊆ Packets {0})
    {n : ℕ} (hn : 0 < n) {x : Obj K P} (hx : x ∈ Words A n) : x = 0 := by
  obtain ⟨I,inst,l,w,pos,mem,len,rfl⟩ := hx
  cases isEmpty_or_nonempty I with
  | inl h =>
    simp only [Fintype.sum_empty] at len
    exact (hn.ne len).elim
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨y,hy,r⟩ := hA (mem i)
    change y ∈ ({0} : Set (Obj K P)) ^ l i at hy
    rw [Set.singleton_pow,Set.mem_singleton_iff,zero_pow (pos i).ne'] at hy
    have e : w i = 0 := by
      by_contra hw
      exact r.ne hw hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) e

variable [Finite P] [Nonempty P]

/-- A nonzero target restricts to the unit, whose unit test cannot vanish
on a list of zero words. -/
theorem below_zero {x : Obj K P} (h : BelowMod x 0) : x = 0 := by
  by_contra hx
  have span : AsymptoticSpan (1 : Obj K P) {0} := by
    have r : ((1 : Obj K P) * x).Res 1 := by rw [one_mul]; exact Obj.Res.one hx
    simpa only [Set.singleton_mul_singleton,one_mul] using
      AsymptoticOrder.run h (Set.mem_singleton x) r
  obtain ⟨A,_,sub,hA⟩ := span 0 1 one_pos
  obtain ⟨n,hn,bound⟩ := ((eventually_gt_atTop 0).and hA).exists
  rw [one_pow,zero_mul] at bound
  obtain ⟨W,_,mem,test⟩ := bound Unit (.subsingle P Unit) (fun _ => 1) rfl
  have e (w) (hw : w ∈ W) : w = 0 := Raw.obj_zero.mp (zero_word sub hn (mem w hw))
  have ht := test (fun _ => 1) (fun _ => ShortEntry.one) (by
    intro w hw
    rw [e w hw]
    simp)
  simp at ht

/-- On a nonzero singleton the price axiom applies directly. -/
theorem rho_modular (p : Price K P) {x y : Obj K P}
    (h : BelowMod x y) : p.ρ x ≤ p.ρ y := by
  by_cases hx : x = 0
  · rw [hx,p.ρ_zero]; exact p.nonneg_ρ y
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (below_zero h)
  obtain ⟨z,hz,le⟩ := p.tx (Set.finite_singleton y) ⟨y,rfl,hy⟩ h
  rw [Set.mem_singleton_iff] at hz
  subst z
  rw [p.ρ_of hx,p.ρ_of hy]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) le

/-- This direction holds for any field on finite nonempty sites. -/
theorem modScale_of_isPrice {p : Obj K P → ℝ} (hp : IsPrice p) : ModScale p := by
  let q : Price K P := ⟨p,hp⟩
  rcases (q.width_nonneg id).eq_or_lt with hw | hw
  · exact Or.inl (Full.collapsed q hw.symm)
  let f := Full.normalized q hw
  refine Or.inr ⟨⟨f.ρ,Full.isPoint f (Full.norm_width q hw)⟩,
    fun _ _ h => rho_modular f h,_,hw,fun x => ?_⟩
  exact (Full.norm_un q hw x).symm.trans
    (congrArg (fun t => q.width id * t) (Full.log f x).symm)

end
end Tensor.Actual
