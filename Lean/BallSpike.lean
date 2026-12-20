import BallBase

/-! A sparse list of local changes can be recorded by one sparse word.
After grouping by that word, all modified entries are fixed spikes. -/
namespace Eto.PermTest
open Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} {J : P → Type} {L : Type} {d q k r : ℕ}

abbrev Edits (J : P → Type) (L : Type) (d q : ℕ) :=
  Fin d → Fin q → Option (Entry (Padded J L))

def marked (u : Entry J → ℤ) (e : Edits J L d q)
    (i : Fin d) (a : Fin q) (x : Entry (Padded J L)) : ℤ :=
  match e i a with
  | none => repeatEntry u x
  | some z => if x = z then 1 else 0

private def scaleMark (u : Entry J → ℤ) (z : Entry J) (e : Edits J L d q)
    (i : Fin d) (a : Fin q) : ℤ :=
  if e i a = none then 1 else u z

private def reset (z : Entry J) (b : P → Fin d → Fin q → Option (Entry (Padded J L)))
    (x : Fin d → Words (Padded J L) q) : Fin d → Words J q :=
  fun i a p => if b p i a = none then (x i a p).1 else z p

private def matchesAll (b : P → Fin d → Fin q → Option (Entry (Padded J L)))
    (x : Fin d → Words (Padded J L) q) : Prop :=
  ∀ p i a v, b p i a = some v → x i a p = v p

private theorem eval_mark (u : Entry J → ℤ) (z : Entry J) (e : Edits J L d q)
    (b : P → Fin d → Fin q → Option (Entry (Padded J L)))
    (x : Fin d → Words (Padded J L) q) (σ : GroupAt P d) (hb : key e σ = b) :
    (∏ i, ∏ a, scaleMark u z e i a) * profile (marked u e) x σ =
      (if matchesAll b x then row u (reset z b x) σ else 0) := by
  have hi := (key_eq e σ b).mp hb
  by_cases ok : matchesAll b x
  · simp only [ok,↓reduceIte]
    unfold profile row base
    rw [prod_comm (s := (univ : Finset (Fin q))), ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro a _
    cases h : e i a with
    | none => simp [marked,scaleMark,h,reset,hi,repeatEntry,act]
    | some v =>
      have hv : act σ x i a = v := by
        funext p
        exact ok p (σ p i) a v (by rw [hi,h])
      simp [marked,scaleMark,h,reset,hi,hv]
  · simp only [ok,↓reduceIte]
    unfold matchesAll at ok
    push Not at ok
    obtain ⟨p,j,a,v,hv,hne⟩ := ok
    let i := (σ p).symm j
    have hj : σ p i = j := (σ p).apply_symm_apply _
    have he : e i a = some v := by rw [← hi p i,hj,hv]
    have bad : act σ x i a ≠ v := by
      intro h
      exact hne (by simpa only [act,hj] using congrFun h p)
    have zero : profile (marked u e) x σ = 0 :=
      prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ a) (by simp [marked,he,bad]))
    rw [zero,mul_zero]

variable [Fintype P] [DecidableEq P] [∀ p, Fintype (J p)] [Fintype L]

theorem Blind.spikes {g : GroupAt P d → ℤ} {u : Entry J → ℤ}
    (h : Blind u q r k g) (hu : u ≠ 0) (e : Edits J L d q) (hs : Sparse e r k)
    (x : Fin d → Words (Padded J L) q) :
    (∑ σ, g σ * profile (marked u e) x σ) = 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hu
  change u z ≠ 0 at hz
  let D := ∏ i, ∏ a, scaleMark u z e i a
  have hD : D ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    apply prod_ne_zero_iff.mpr
    intro a _
    unfold scaleMark
    split <;> simp [hz]
  apply mul_left_cancel₀ hD
  rw [mul_zero,mul_sum]
  have fiber (b : P → Fin d → Fin q → Option (Entry (Padded J L))) :
      (∑ σ, if key e σ = b then D * (g σ * profile (marked u e) x σ) else 0) = 0 := by
    calc
      _ = (if matchesAll b x then 1 else 0) * (∑ σ, if key e σ = b then
          g σ * row u (reset z b x) σ else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro σ _
        by_cases hb : key e σ = b
        · simp only [hb, ↓reduceIte]
          rw [mul_left_comm]
          change g σ * ((∏ i, ∏ a, scaleMark u z e i a) * _) = _
          rw [eval_mark u z e b x σ hb]
          split <;> simp
        · simp [hb]
      _ = 0 := by
        apply mul_eq_zero_of_right
        convert h _ e hs b (reset z b x) using 1
        apply sum_congr rfl
        intro σ _
        congr
  simpa using grouped_sum (key e) (fun _ => 1)
    (fun σ => D * (g σ * profile (marked u e) x σ)) fiber

end
end Eto.PermTest
