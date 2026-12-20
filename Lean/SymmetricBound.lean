import FreeLeg
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Basic

/-!
# Symmetric tests and polynomial reconstruction

The dictionary may be infinite. Each row and the target must be
individually invariant under permuting the positions. Symmetrizing an
integer test uses a sum over the group, with no division. The dictionary
is compressed by recording the multiplicities of the letters.
-/

noncomputable section
namespace Eto.Rebuild

variable {X W : Type} {d : ℕ}

def Symmetric {S : Type} (f : (Fin d → X) → S) : Prop :=
  ∀ (a : Fin d → X) (σ : Equiv.Perm (Fin d)), f (a ∘ σ) = f a

private def symTest (e : (Fin d → X) → ℤ) (a : Fin d → X) : ℤ :=
  ∑ σ : Equiv.Perm (Fin d), e (a ∘ σ)

private theorem symTest_invariant (e : (Fin d → X) → ℤ) : Symmetric (symTest e) := by
  intro a σ
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin d) => e (a ∘ τ))

variable [Fintype X]

private theorem symTest_pair (e : (Fin d → X) → ℤ) (v : (Fin d → X) → ℚ) (hv : Symmetric v) :
    (∑ a, (symTest e a : ℚ) * v a) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℚ) * ∑ a, (e a : ℚ) * v a := by
  simp only [symTest,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl X)) _ _ fun a => ?_
  change (e (a ∘ σ) : ℚ) * v a = (e (a ∘ σ) : ℚ) * v (a ∘ σ)
  rw [hv a σ]

private def hist (a : Fin d → X) : Sym X d :=
  ⟨Finset.univ.val.map a, by simp⟩

omit [Fintype X] in
private theorem same_hist (v : (Fin d → X) → ℚ) (hv : Symmetric v)
    (a b : Fin d → X) (h : hist a = hist b) : v a = v b := by
  classical
  have count (w : Fin d → X) (x : X) :
      (hist w).val.count x = Fintype.card {i // w i = x} := by
    simp [hist,Fintype.card_subtype]
  let E (x : X) : {i // a i = x} ≃ {i // b i = x} :=
    Fintype.equivOfCardEq (by rw [← count,← count,h])
  have eq : b ∘ (Equiv.ofFiberEquiv E) = a := funext (Equiv.ofFiberEquiv_map E)
  exact (congrArg v eq).symm.trans (hv b (Equiv.ofFiberEquiv E))

private theorem choose_le_hist (X : Type) [Fintype X] (d : ℕ) :
    (Fintype.card X + d - 1).choose d ≤ (d+1)^Fintype.card X := by
  classical
  let f (m : Sym X d) (x : X) := (m.filterNe x).1
  have inj : Function.Injective f := by
    intro a b eq
    apply Sym.ext
    ext x
    exact congrArg Fin.val (congrFun eq x)
  simpa only [Sym.card_sym_eq_choose, Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

/-- A finite subset of the invariant dictionary spanning every original row. -/
theorem symmetric_basis_choose (R : W → (Fin d → X) → ℚ) (hR : ∀ w, Symmetric (R w)) :
    ∃ (B : Type) (_ : Fintype B) (r : B → W),
      Fintype.card B ≤ (Fintype.card X + d - 1).choose d ∧
      ∀ w : W, ∃ c : B → ℚ, ∀ a, R w a = ∑ b, c b * R (r b) a := by
  classical
  let S (w : W) (u : Sym X d) :=
    if h : ∃ a, hist a = u then R w h.choose else 0
  have back (w : W) (a : Fin d → X) : S w (hist a) = R w a := by
    have h : ∃ b, hist b = hist a := ⟨a,rfl⟩
    unfold S
    rw [dite_eq_left h]
    exact same_hist _ (hR w) _ a h.choose_spec
  obtain ⟨B,r,_,sp,li⟩ := exists_linearIndependent' ℚ S
  let : Finite B := li.finite
  let : Fintype B := Fintype.ofFinite B
  refine ⟨B,inferInstance,r,?_,fun w => ?_⟩
  · simpa only [Module.finrank_pi,Sym.card_sym_eq_choose] using
      li.fintype_card_le_finrank
  have mem : S w ∈ Submodule.span ℚ (Set.range (S ∘ r)) := by
    rw [sp]
    exact Submodule.subset_span (Set.mem_range_self w)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  exact ⟨c, fun a => by
    simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,back]
      using (congrFun hc (hist a)).symm⟩

theorem symmetric_bound_choose (R : W → (Fin d → X) → ℚ) (v : (Fin d → X) → ℚ)
    (hR : ∀ w, Symmetric (R w)) (hv : Symmetric v)
    (test : ∀ e : (Fin d → X) → ℤ, Symmetric e →
      (∀ w, ∑ a, (e a : ℚ) * R w a = 0) → ∑ a, (e a : ℚ) * v a = 0) :
    ∃ (B : Type) (_ : Fintype B) (r : B → W) (c : B → ℚ),
      Fintype.card B ≤ (Fintype.card X + d - 1).choose d ∧ ∀ a, v a = ∑ b, c b * R (r b) a := by
  obtain ⟨B,fin,r,sz,span⟩ := symmetric_basis_choose R hR
  suffices ∃ c : B → ℚ, ∀ a, v a = ∑ b, c b * R (r b) a by
    obtain ⟨c,hc⟩ := this
    exact ⟨B,fin,r,c,sz,hc⟩
  apply (FreeLeg.integral_test_iff v (R ∘ r)).mp
  intro e he
  have killed (w : W) : ∑ a, (symTest e a : ℚ) * R w a = 0 := by
    rw [symTest_pair _ _ (hR w)]
    exact mul_eq_zero_of_right _ ((FreeLeg.integral_test_iff (R w) (R ∘ r)).mpr (span w) e he)
  have ht := test (symTest e) (symTest_invariant e) killed
  rw [symTest_pair _ _ hv] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (Equiv.Perm (Fin d)) ≠ 0))

theorem symmetric_basis (R : W → (Fin d → X) → ℚ) (hR : ∀ w, Symmetric (R w)) :
    ∃ (B : Type) (_ : Fintype B) (r : B → W),
      Fintype.card B ≤ (d+1)^Fintype.card X ∧
      ∀ w : W, ∃ c : B → ℚ, ∀ a, R w a = ∑ b, c b * R (r b) a := by
  obtain ⟨B,fin,r,sz,h⟩ := symmetric_basis_choose R hR
  exact ⟨B,fin,r,sz.trans (choose_le_hist X d),h⟩

theorem symmetric_bound (R : W → (Fin d → X) → ℚ) (v : (Fin d → X) → ℚ)
    (hR : ∀ w, Symmetric (R w)) (hv : Symmetric v)
    (test : ∀ e : (Fin d → X) → ℤ, Symmetric e →
      (∀ w, ∑ a, (e a : ℚ) * R w a = 0) → ∑ a, (e a : ℚ) * v a = 0) :
    ∃ (B : Type) (_ : Fintype B) (r : B → W) (c : B → ℚ),
      Fintype.card B ≤ (d+1)^Fintype.card X ∧ ∀ a, v a = ∑ b, c b * R (r b) a := by
  obtain ⟨B,fin,r,c,sz,h⟩ := symmetric_bound_choose R v hR hv test
  exact ⟨B,fin,r,c,sz.trans (choose_le_hist X d),h⟩

/-- Uniform exponential budget when the alphabet has at most d letters. -/
theorem symmetric_bound_four (R : W → (Fin d → X) → ℚ) (v : (Fin d → X) → ℚ)
    (hR : ∀ w, Symmetric (R w)) (hv : Symmetric v)
    (test : ∀ e : (Fin d → X) → ℤ, Symmetric e →
      (∀ w, ∑ a, (e a : ℚ) * R w a = 0) → ∑ a, (e a : ℚ) * v a = 0)
    (size : Fintype.card X ≤ d) :
    ∃ (B : Type) (_ : Fintype B) (r : B → W) (c : B → ℚ),
      Fintype.card B ≤ 4^d ∧ ∀ a, v a = ∑ b, c b * R (r b) a := by
  obtain ⟨B,fin,r,c,sz,h⟩ := symmetric_bound_choose R v hR hv test
  refine ⟨B,fin,r,c,sz.trans ?_,h⟩
  calc
    _ ≤ 2^(Fintype.card X + d - 1) := Nat.choose_le_two_pow _ _
    _ ≤ 2^(2*d) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^d := by rw [pow_mul]; rfl

end Eto.Rebuild

#print axioms Eto.Rebuild.symmetric_basis
#print axioms Eto.Rebuild.symmetric_bound
#print axioms Eto.Rebuild.symmetric_bound_choose
#print axioms Eto.Rebuild.symmetric_bound_four
