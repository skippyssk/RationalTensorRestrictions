import Concrete

/-!
The literal local matrices determine integral restrictions. The tail
index retains its bound, so out-of-range tail palettes are empty.
For an empty remainder the scalar unit is itself a restriction.
-/

open Filter
namespace Eto
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Tensor

variable {P : Type} [Fintype P] [DecidableEq P] {I J : P → Type}
    [∀ p, Fintype (J p)] {q : ℕ}

/-- Each matrix list entry is a layout restriction. -/
theorem contract_res (u : (∀ p, J p) → ℤ) (M : SiteMatrices I J q) :
    ((cart J).pow q).Res (tpow u q) ((cart I).pow q) (contract u M) := by
  let f (p : P) (w : Words J q × Words I q) :=
    M p (fun i => w.2 i p) (fun i => w.1 i p)
  rw [Layout.res_iff]
  refine ⟨fun w => ∏ p, f p w, ⟨Finset.univ,1,f,?_,fun _ => (one_mul _).symm⟩,fun _ => rfl⟩
  intro p a b e
  exact congrArg₂ (M p) (funext fun i => e.2 i p rfl) (funext fun i => e.1 i p rfl)

private theorem tail_res_zero (u : (∀ p, J p) → ℤ) :
    ((cart J).pow 0).Res (tpow u 0) ((cart I).pow 0) (fun _ => (1 : ℤ)) := by
  rw [Layout.res_iff]
  refine ⟨fun _ => 1, Layout.pure_const _ _, fun _ => ?_⟩
  simp

private def tail_palette {m : ℕ} (u : (∀ p, J p) → ℤ)
    (D : Fin m → Type) [∀ i, Fintype (D i)]
    (T : ∀ i, D i → SiteMatrices I J i.val) (r : ℕ) :
    Palette (cart I) (cart J) u r where
  I := Σ h : {_a : Unit // r < m}, D ⟨r,h.property⟩
  z i x := if r = 0 then 1 else contract u (T ⟨r,i.1.property⟩ i.2) x
  valid := by
    intro i
    by_cases hr : r = 0
    · subst r
      exact tail_res_zero (I := I) u
    · simp only [ite_eq_right hr]
      exact contract_res _ _

variable {K : Type} [Field K] [CharZero K]

/-- Recover the same witnesses in the layout formulation. -/
theorem Concrete.adelic {t : (∀ p,I p) → ℤ} {u : (∀ p,J p) → ℤ}
    (h : Concrete K t u) : Adelic K (cart I) t (cart J) u := by
  intro c ε b hc he hb
  obtain ⟨q,H,hq,A,finA,D,finD,M,T,large⟩ := h c ε b hc he hb
  let F : Palette (cart I) (cart J) u q :=
    ⟨A,fun i => contract u (M i),fun i => contract_res u (M i)⟩
  refine ⟨q,H,hq,F,tail_palette u D T,fun _ _ => rfl,?_⟩
  filter_upwards [large] with n hn σ small
  obtain ⟨N,r,e,len,seed,W,fin,a,v,d,k,hw,hd,hk,hk',err⟩ := hn σ small
  refine ⟨N,r.val,e,Nat.le_of_lt_succ r.isLt,len,seed,W,fin,a,
    fun i => ⟨⟨(),r.isLt⟩,v i⟩,d,k,hw,hd,hk,hk',?_⟩
  exact err

end Eto

#print axioms Eto.contract_res
#print axioms Eto.Concrete.adelic
