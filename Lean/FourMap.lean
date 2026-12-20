import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Linarith

/-!
# Two coordinates for a four-point subspace of a pseudometric

The coordinates are defined on the whole space. Each is the minimum
of two shifted distance functions. On the selected points each of the
six unordered pairs is realized by at least one coordinate.
-/

namespace Eto.Wires

variable {P : Type} (d : P → P → ℝ) (hz : ∀ i, d i i = 0)
    (hs : ∀ i j, d i j = d j i) (ht : ∀ i j k, d i k ≤ d i j + d j k)

include hz hs ht

/-- Realize the three successive distances of an alternating path. -/
private theorem path (a b c e : P)
    (h : d a b + d c e ≤ d a e + d b c) :
    ∃ f : P → ℝ, (∀ i j, |f i - f j| ≤ d i j) ∧
      f b - f a = d a b ∧ f b - f c = d b c ∧ f e - f c = d c e := by
  let f (x : P) := min (d x a) (d a b - d b c + d x c)
  have step (i j : P) : f i ≤ d i j + f j := by
    unfold f
    by_cases h : d j a ≤ d a b - d b c + d j c
    · rw [min_eq_left h]
      exact (min_le_left ..).trans (ht i j a)
    · rw [min_eq_right (le_of_not_ge h)]
      apply (min_le_right ..).trans
      linarith only [ht i j c]
  have fa : f a = 0 := by
    unfold f
    rw [hz,min_eq_left]
    linarith only [ht b a c, hs b a]
  have fb : f b = d a b := by
    unfold f
    rw [hs b a,sub_add_cancel,min_self]
  have fc : f c = d a b - d b c := by
    unfold f
    rw [hz,add_zero,min_eq_right]
    linarith only [ht a c b,hs a c, hs b c]
  have fe : f e = d a b - d b c + d c e := by
    unfold f
    rw [hs e a,hs e c,min_eq_right]
    linarith only [h]
  refine ⟨f,?_,by rw [fb,fa,sub_zero],by rw [fb,fc,sub_sub_cancel],
    by rw [fe,fc,add_sub_cancel_left]⟩
  intro i j
  exact abs_le.mpr ⟨by linarith only [step j i,hs i j],by linarith only [step i j]⟩

private theorem ordered (a b c e : P)
    (h₁ : d a b + d c e ≤ d a e + d b c)
    (h₂ : d a c + d b e ≤ d a e + d b c) :
    ∃ f g : P → ℝ, (∀ i j, max |f i-f j| |g i-g j| ≤ d i j) ∧
      ∀ i ∈ ({a,b,c,e} : Set P), ∀ j ∈ ({a,b,c,e} : Set P),
        max |f i-f j| |g i-g j| = d i j := by
  obtain ⟨f,hf,fab,fbc,fce⟩ := path d hz hs ht a b c e h₁
  obtain ⟨g,hg,gca,gae,geb⟩ := path d hz hs ht c a e b (by
    linarith only [h₂, hs c a, hs e b, hs c b])
  have lip (i j : P) := max_le (hf i j) (hg i j)
  let exactOn (i j : P) := max |f i-f j| |g i-g j| = d i j
  have diag (i : P) : exactOn i i := by simp [exactOn,hz]
  have rev (i j : P) (h : exactOn i j) : exactOn j i := by
    unfold exactOn
    rw [abs_sub_comm (f j),abs_sub_comm (g j),hs j i]
    exact h
  have left (i j : P) (h : |f i-f j| = |d i j|) : exactOn i j := by
    exact le_antisymm (lip i j)
      (le_max_of_le_left (h.symm ▸ le_abs_self (d i j)))
  have right (i j : P) (h : |g i-g j| = |d i j|) : exactOn i j := by
    exact le_antisymm (lip i j)
      (le_max_of_le_right (h.symm ▸ le_abs_self (d i j)))
  have ab := left a b (by rw [abs_sub_comm, fab])
  have bc := left b c (by rw [fbc])
  have ce := left c e (by rw [abs_sub_comm, fce])
  have ca := right c a (by rw [abs_sub_comm, gca])
  have ae := right a e (by rw [gae])
  have eb := right e b (by rw [abs_sub_comm, geb])
  refine ⟨f,g,lip,?_⟩
  intro i hi j hj
  change exactOn i j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | exact diag _ | assumption | exact rev _ _ (by assumption)

/-- A pair of real coordinates is globally nonexpansive in the max norm
and isometric on any four designated points. Repetitions are allowed. -/
theorem four_map (a b c e : P) :
    ∃ f g : P → ℝ, (∀ i j, max |f i-f j| |g i-g j| ≤ d i j) ∧
      ∀ i ∈ ({a,b,c,e} : Set P), ∀ j ∈ ({a,b,c,e} : Set P),
        max |f i-f j| |g i-g j| = d i j := by
  have swap₁ : ({a,b,c,e} : Set P) = {a,c,e,b} := by
    ext i
    simp [or_comm,or_left_comm]
  have swap₂ : ({a,b,c,e} : Set P) = {a,b,e,c} := by
    ext i
    simp [or_comm]
  rcases le_total (d a b + d c e) (d a e + d b c) with h|h
  · rcases le_total (d a c + d b e) (d a e + d b c) with g|g
    · exact ordered d hz hs ht a b c e h g
    · rw [swap₂]
      exact ordered d hz hs ht a b e c (by linarith only [hs e c,h,g]) g
  · rcases le_total (d a c + d b e) (d a b + d c e) with g|g
    · rw [swap₁]
      exact ordered d hz hs ht a c e b (by linarith only [hs e b,g])
        (by linarith only [hs c b,h])
    · rw [swap₂]
      exact ordered d hz hs ht a b e c (by linarith only [hs e c,g]) (by
        linarith only [h,g])

end Eto.Wires

#print axioms Eto.Wires.four_map
