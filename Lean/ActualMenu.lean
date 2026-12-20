/- AI-generated Lean comparison. See README.md, NOTICE and LICENSE. -/
import ActualSpan

open Real Finset Discrete
open scoped Pointwise
namespace Tensor.Actual
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence.Tensor (Layout)

noncomputable section
variable {P : Type} [Finite P] [Nonempty P]
local notation "O" => Obj ℚ P


private theorem joint (φ : Point ℚ P) {J : Type} [Fintype J] (w : J → O) :
    ∃ y : O, (∀ j, y.Res (w j)) ∧ φ y = ∑ j, φ (w j) := by
  classical
  obtain ⟨X,_,L,t,read,eq⟩ :=
    (readingRules ℚ P).exists_rep (fun j => tensorClass (w j))
  refine ⟨(Raw.of L (∑ j, t j)).obj,?_,?_⟩
  · intro j
    refine Obj.Res.trans ?_ (tensorClass_eq.mp (eq j)).1
    rw [Obj.res_obj]
    refine (reads_res t read (t j)).mpr ⟨fun i => if i = j then t j else 0,?_,by simp⟩
    intro i
    dsimp only
    split
    · subst i
      exact Layout.res_refl _ _
    · exact Raw.res_zero (Raw.of L (t i)) (s := Raw.of L (0 : X → ℚ)) rfl
  · rw [φ.property.direct L t read]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨a,b⟩ := tensorClass_eq.mp (eq j)
    exact le_antisymm (φ.property.res b) (φ.property.res a)

private theorem joined_le (φ : Point ℚ P) (W : Finset O) {b : ℝ}
    (le : ∀ x ∈ W, φ x ≤ b) :
    ∃ d : O, (∀ x ∈ W, d.Res x) ∧ φ d ≤ #W * b := by
  let e := (Fintype.equivFin ↥W).symm
  obtain ⟨d,hd,eq⟩ := joint φ fun j => (e j).val
  refine ⟨d,?_,?_⟩
  · intro x hx
    obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
    simpa only [h] using hd i
  · rw [eq]
    refine (sum_le_card_nsmul _ _ _ (fun i _ => le _ (e i).property)).trans ?_
    simp [nsmul_eq_mul]


omit [Finite P] [Nonempty P] in
private theorem span_dominated {x : O} {U V : Set O}
    (h : AsymptoticSpan x U) (s : Dominated U V) : AsymptoticSpan x V := by
  intro c ε he
  obtain ⟨A,f,g,t⟩ := h c ε he
  refine ⟨A,f,?_,t⟩
  intro a ha
  obtain ⟨y,hy,r⟩ := g ha
  obtain ⟨z,hz,e⟩ := s.pow a.1 hy
  exact ⟨z,hz,e.trans r⟩

/-- The polynomial number of distinct products of a fixed finite menu
does not change its exponential value bound. -/
theorem menu_le (φ : Point ℚ P) (hm : φ.Modular) {V : Set O} (finite : V.Finite)
    {x : O} (h : AsymptoticOrder {x} V) {b : ℝ} (hb : 0 ≤ b)
    (le : ∀ y ∈ V, φ y ≤ b) : φ x ≤ b := by
  classical
  let := finite.fintype
  let f : O →* ℝ := ⟨⟨φ.val,φ.property.one⟩,φ.property.mul⟩
  apply le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card ↥V) hb
  intro n _
  let prodWord (w : Fin n → V) := ∏ i, (w i).val
  let W := univ.image prodWord
  have few : #W ≤ (n + 1)^Fintype.card ↥V := by
    apply card_image_le_of_smul
    intro σ w
    exact σ.symm.prod_comp (fun i => (w i).val)
  have size : (#W : ℝ) ≤ exp (0 + Fintype.card ↥V * log (n+1)) := by
    rw [zero_add, ← Real.log_pow, Real.exp_log (by positivity)]
    exact_mod_cast few
  have small : ∀ y ∈ W, φ y ≤ b^n := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    change f (∏ i, (w i).val) ≤ _
    rw [map_prod]
    refine (prod_le_prod₀ (fun _ _ => φ.property.nonneg _)
      (fun i _ => le _ (w i).property)).trans ?_
    simp
  obtain ⟨d,r,hd⟩ := joined_le φ W small
  have dom : Dominated (V^n) {d} := by
    intro y hy
    obtain ⟨w,eq⟩ := Set.mem_pow.mp hy
    rw [List.prod_ofFn] at eq
    exact ⟨d,rfl,r y (mem_image.mpr ⟨w,mem_univ _,eq⟩)⟩
  have span := (h.pow n).buy (Set.pow_mem_pow (Set.mem_singleton _))
  have cover := hm (x^n) d ((object_span _ _).mp (span_dominated span dom))
  change f x ^ n ≤ _
  rw [← map_pow]
  exact (cover.trans hd).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left size (pow_nonneg hb _))

omit [Finite P] [Nonempty P] in
private theorem positive_value (φ : Point ℚ P) {x : O} (hx : x ≠ 0) : 1 ≤ φ x := by
  exact φ.property.one.ge.trans (φ.property.res (Obj.Res.one hx))

omit [Finite P] [Nonempty P] in
private theorem bits_nonneg (φ : Point ℚ P) (x : O) :
    0 ≤ logb 2 (φ x) := by
  by_cases hx : x = 0
  · rw [hx,φ.property.zero,logb_zero]
  exact logb_nonneg one_lt_two (positive_value φ hx)

omit [Finite P] [Nonempty P] in
private theorem bits_mono (φ : Point ℚ P) {x y : O} (h : φ x ≤ φ y) :
    logb 2 (φ x) ≤ logb 2 (φ y) := by
  by_cases hx : x = 0
  · rw [hx,φ.property.zero,logb_zero]
    exact bits_nonneg φ _
  exact logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le (positive_value φ hx)) h

/-- A modular scale satisfies all finite-menu transactions. The zero
object has dummy log value zero, including at positive scales. -/
theorem isPrice_of_modScale {p : O → ℝ} (h : ModScale p) : IsPrice p := by
  classical
  rcases h with e | ⟨φ,hm,a,ha,e⟩
  · refine ⟨e _,fun _ => by simp [e],fun _ _ => by simp [e],fun _ => by simp [e],?_⟩
    rintro x V _ ⟨y,hy,_⟩ _
    exact ⟨y,hy,by simp [e]⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e,φ.property.zero,logb_zero,mul_zero]
  · intro x
    rw [e]
    exact mul_nonneg ha.le (bits_nonneg φ _)
  · intro x y hx hy
    have h₁ : 0 < φ x := zero_lt_one.trans_le (positive_value φ hx)
    have h₂ : 0 < φ y := zero_lt_one.trans_le (positive_value φ hy)
    rw [e,e,e,φ.property.mul,logb_mul h₁.ne' h₂.ne',mul_add]
  · intro x y r
    rw [e,e]
    exact mul_le_mul_of_nonneg_left (bits_mono φ (φ.property.res r)) ha.le
  · rintro x V finite ⟨z,hz,_⟩ tx
    obtain ⟨y,hy,maximal⟩ := finite.toFinset.exists_max_image φ.val
      ⟨z,finite.mem_toFinset.mpr hz⟩
    have le := menu_le φ hm finite tx (φ.property.nonneg y) fun u hu =>
      maximal u (finite.mem_toFinset.mpr hu)
    refine ⟨y,finite.mem_toFinset.mp hy,?_⟩
    rw [e,e]
    exact mul_le_mul_of_nonneg_left (bits_mono φ le) ha.le

end
end Tensor.Actual
