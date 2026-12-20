import EtoStatement
import Letters

/-!
# Forgetting the block constraints

A fixed palette supplies pure kernels with a common height bound.
Pulling one kernel back for each block and multiplying gives an ordinary
pure kernel on the original coordinates. This proof needs only the
singleton-seed instance of the blocked comparison.
-/

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.RankCircuits
open Filter
namespace Eto
noncomputable section

variable {S X Y : Type} {n N q r k : ℕ}
variable {L : Layout S X} {M : Layout S Y} {u : Y → ℤ} {t : X → ℤ}

private abbrev Ker (X Y : Type) (n : ℕ) :=
  ((Fin n → X) × (Fin n → Y)) → ℚ

private theorem palette_kernels [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
    (A : Palette L M u q) :
    ∃ (h : ℕ) (f : A.I → Ker X Y q),
      (∀ i, Modular.Pure h ((L.pow q).prod (M.pow q)) (f i)) ∧
      ∀ i x, applyK (f i) (tpow (fun y => (u y : ℚ)) q) x = (A.z i x : ℚ) := by
  choose g loc act using fun i => res_local (A.valid i)
  let a (w : A.I × S × (Fin q → Y) × (Fin q → X)) : ℚ := g w.1 w.2.1 w.2.2
  obtain ⟨h,b⟩ := Small.exists_forall (f := a) (fun _ => ⟨_,rfl⟩)
  refine ⟨h,fun i p => ∏ s, (g i s p.swap : ℚ),fun i => Pure.iff.mpr ?_,?_⟩
  · exact ⟨fun s p => (g i s p.swap : ℚ),
      fun s x y h => congrArg Int.cast (loc i s _ _ ⟨h.2,h.1⟩),
      fun s p => b (i,s,p.swap),fun _ => rfl⟩
  · intro i x
    rw [act, applyK_eq, Int.cast_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [Prod.swap_prod_mk, Int.cast_mul, Int.cast_prod, tpow_apply]
    exact mul_comm _ _

private theorem pure_product [Fintype S] {f : Fin N → X → ℚ}
    (h : ∀ i, Modular.Pure k L (f i)) :
    Modular.Pure (k*N) L (fun x => ∏ i, f i x) := by
  choose g loc b eq using fun i => Pure.iff.mp (h i)
  refine Pure.iff.mpr ⟨fun s x => ∏ i, g i s x,
    fun s x y h => Finset.prod_congr rfl fun i _ => loc i s x y h,?_,?_⟩
  · intro s x
    simpa using Small.prod (s := Finset.univ) (f := fun i => g i s x)
      (fun i _ => b i s x)
  · intro x
    simp only [eq]
    exact Finset.prod_comm

private def assemble (e : Split n N q r) (f : Fin N → Ker X Y q)
    (g : Ker X Y r) : Ker X Y n :=
  fun p => (∏ a, f a (front e p.1 a,front e p.2 a)) * g (back e p.1,back e p.2)

private theorem assemble_pure [Fintype S] {d : ℕ} (e : Split n N q r)
    {f : Fin N → Ker X Y q} {g : Ker X Y r}
    (hf : ∀ i, Modular.Pure k ((L.pow q).prod (M.pow q)) (f i))
    (hg : Modular.Pure d ((L.pow r).prod (M.pow r)) g) :
    Modular.Pure (k*N+d) ((L.pow n).prod (M.pow n)) (assemble e f g) := by
  have h₁ (a : Fin N) : ((L.pow n).prod (M.pow n)).Local ((L.pow q).prod (M.pow q))
      (fun p => (front e p.1 a,front e p.2 a)) :=
    fun _ _ _ h => ⟨fun _ => h.1 _,fun _ => h.2 _⟩
  have h₂ : ((L.pow n).prod (M.pow n)).Local ((L.pow r).prod (M.pow r))
      (fun p => (back e p.1,back e p.2)) :=
    fun _ _ _ h => ⟨fun _ => h.1 _,fun _ => h.2 _⟩
  exact (pure_product fun a => (hf a).pull (h₁ a)).mul (hg.pull h₂)

private def split_index (e : Split n N q r) :
    (Fin n → Y) ≃ (Fin N → Fin q → Y) × (Fin r → Y) :=
  ((e.arrowCongr (Equiv.refl Y)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

private theorem assemble_apply [Fintype Y] (e : Split n N q r)
    (f : Fin N → Ker X Y q) (g : Ker X Y r) (v : Y → ℚ) (x : Fin n → X) :
    applyK (assemble e f g) (tpow v n) x =
      (∏ i, applyK (f i) (tpow v q) (front e x i)) *
        applyK g (tpow v r) (back e x) := by
  rw [applyK_eq, ← Equiv.sum_comp (split_index e).symm
    (fun y => assemble e f g (x,y) * tpow v n y), Fintype.sum_prod_type]
  simp only [applyK_eq,Fintype.prod_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ys _ => Finset.sum_congr rfl fun y _ => ?_
  let z := (split_index e).symm (ys,y)
  have eq : (front e z,back e z) = (ys,y) := (split_index e).apply_symm_apply _
  have hf : front e z = ys := congrArg Prod.fst eq
  have hb : back e z = y := congrArg Prod.snd eq
  change assemble e f g (x,z) * tpow v n z = _
  rw [split_power v e]
  simp only [assemble,hf,hb,Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm]
  rfl

private theorem small_scalar {d : ℕ} {a : ℤ} (hd : d ≤ k) (ha : |a| ≤ 2^k) :
    Modular.Small k ((a : ℚ) / 2^d) := by
  constructor
  · rw [abs_div, abs_of_pos (show 0 < (2 : ℚ)^d by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ one_le_two)).trans (by exact_mod_cast ha)
  · apply Whole.relax _ hd
    exact ⟨a, div_mul_cancel₀ _ (by positivity)⟩

private theorem apply_mixture [Fintype Y] {I : Type} [Fintype I]
    (d : I → ℚ) (f : I → X × Y → ℚ) (v : Y → ℚ) (x : X) :
    applyK (fun p => ∑ i, d i * f i p) v x =
      ∑ i, d i * applyK (f i) v x := by
  simp only [applyK_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Forgetting the partition and the finite dictionary gives the ordinary
modular comparison with the same precision and broadcast parameters. -/
theorem Blocked.comparison [Finite X] [Finite Y] [Finite S] [Nonempty S]
    (h : Blocked L t M u) :
    Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ)) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite S
  intro c hc
  obtain ⟨q,H,hq,A,T,_,ev⟩ := h c c 1 hc hc (by decide)
  obtain ⟨K,F,pureF,actF⟩ := palette_kernels A
  choose D G pureG actG using fun r => palette_kernels (T r)
  let B := (Finset.range (q+1)).sup D
  refine ⟨H+(K+B),?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with n hn hn1
  obtain ⟨N,r,e,hr,len,_,W,inst,a,v,d,z,count,hd,hz,err⟩ :=
    hn id (fun _ => Finset.card_le_one.mpr (fun x hx y hy =>
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
  have hB : D r ≤ B := Finset.le_sup (Finset.mem_range.mpr (by simpa using hr))
  have hN : N ≤ n := by
    have := Nat.le_mul_of_pos_right N hq
    omega
  let f (w : W) := assemble e (fun i => F (a w i)) (G r (v w))
  let δ (w : W) : ℚ := z w / 2^d
  let vq (y : Y) : ℚ := u y
  refine ⟨fun p => ∑ w, δ w * f w p,
    ⟨W,inst,fun w p => δ w * f w p,count,?_,fun _ => rfl⟩,?_⟩
  · intro w
    have hf := assemble_pure e (fun i => pureF (a w i)) (pureG r (v w))
    refine ((Pure.const _ (small_scalar hd (hz w))).mul hf).mono ?_
    rw [add_mul, add_mul]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left K hN)
      (hB.trans (Nat.le_mul_of_pos_right B hn1))) _
  · intro x
    rw [apply_mixture]
    change Error _ (_ - ∑ w, δ w * applyK (f w) (tpow vq n) x)
    have eq (w : W) : applyK (f w) (tpow vq n) x =
        (word e A (T r) (a w) (v w) x : ℚ) := by
      unfold f vq word
      rw [assemble_apply]
      simp only [actF, actG,Int.cast_mul,Int.cast_prod]
    simp_rw [eq]
    exact err x

end
end Eto
