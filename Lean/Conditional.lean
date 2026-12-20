import ChainEntropy
import KernelLaw

/-!
# Conditional entropy bounds from a single channel

Condition on any finite observation of the output label. The witness
kernel is unchanged across all conditioning events and all sites.
For a tuple of sites the conditioning cost is paid once.
-/

namespace Eto.Joint
open Eto.Gibbs
open scoped Classical

variable {X U C : Type} [Fintype X] [Fintype U]
    {s : X → Prop} {v : U → Prop} {h : X → ℝ}

/-- Conditioning on a positive-mass event preserves the support requirement. -/
theorem Law.condition (hh : Law h s) (c : X → C) (z : C) (hz : marg h c z ≠ 0) :
    Law (given h c z) s := by
  refine ⟨given_nonneg h c hh.1 z, given_sum h c z hz,fun x hx => hh.2.2 x ?_⟩
  intro h0
  exact hx (by simp [given,h0])

variable {P : Type} {I B : P → Type} [∀ p,Fintype (I p)] [∀ p,Fintype (B p)]
    [Fintype C] {f : ∀ p, X → I p} {g : ∀ p, U → B p}
    {K : X → U → ℝ} {n : ℕ} {E : P → ℝ}

/-- Transport the conditional entropy, averaged over the observation. -/
theorem Witness.conditional_average (hw : Witness s v f g K n E) (hh : Law h s)
    (c : X → C) (p : P) :
    (∑ z, marg h c z * H (given h c z) (f p)) ≤
      n * (∑ z, marg h c z * H (push K (given h c z)) (g p)) + E p := by
  have total : ∑ z, marg h c z = 1 := by
    simpa only [mul_one,hh.2.1] using marg_sum h c (fun _ => 1)
  calc
    _ ≤ ∑ z, marg h c z * (n * H (push K (given h c z)) (g p) + E p) := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : marg h c z = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (hw.bound (hh.condition c z hz) p)
        (Finset.sum_nonneg fun x _ => hh.1 x)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (marg h c _) (n:ℝ),
        ← Finset.mul_sum,← Finset.sum_mul,total,one_mul]

/-- Joint entropy of the observation with one reported coordinate. -/
theorem Witness.conditional (hw : Witness s v f g K n E) (hh : Law h s)
    (c : X → C) (p : P) :
    H h (fun x => (c x,f p x)) ≤
      H h c + n * (∑ z, marg h c z * H (push K (given h c z)) (g p)) + E p := by
  rw [H,chain_entropy h c (f p) hh.1 hh.2.1,add_assoc]
  exact add_le_add_right (hw.conditional_average hh c p) _

/-- A finite tuple, allowing repetitions. The same conditional pushforward
is used for every reported coordinate in the tuple. -/
theorem Witness.conditional_tuple {Q : Type} [Fintype Q] [DecidableEq Q]
    (hw : Witness s v f g K n E) (hh : Law h s) (c : X → C) (a : Q → P) :
    H h (fun x => (c x,fun q => f (a q) x)) ≤
      H h c + ∑ q, (n * (∑ z, marg h c z * H (push K (given h c z)) (g (a q))) + E (a q)) := by
  rw [H,chain_entropy h c (fun x q => f (a q) x) hh.1 hh.2.1]
  apply add_le_add_right
  calc
    _ ≤ ∑ z, marg h c z * ∑ q, H (given h c z) (f (a q)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : marg h c z = 0
      · simp [hz]
      have hy := hh.condition c z hz
      exact mul_le_mul_of_nonneg_left
        (entropy_tuple_dec (D := fun q => I (a q)) (given h c z) (fun q => f (a q))
          hy.1 hy.2.1) (Finset.sum_nonneg fun x _ => hh.1 x)
    _ = ∑ q, ∑ z, marg h c z * H (given h c z) (f (a q)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun q _ => hw.conditional_average hh c (a q)

/-- Bound the entropy of any observable determined on the support by
the conditioning variable and the reported tuple. -/
theorem Witness.conditional_observable {Q D : Type} [Fintype Q] [Fintype D]
    (hw : Witness s v f g K n E) (hh : Law h s) (c : X → C) (a : Q → P) (d : X → D)
    (proj : ∀ x y, h x ≠ 0 → h y ≠ 0 → c x = c y →
      (∀ q, f (a q) x = f (a q) y) → d x = d y) :
    H h d ≤ H h c +
      ∑ q, (n * (∑ z, marg h c z * H (push K (given h c z)) (g (a q))) + E (a q)) := by
  refine le_trans ?_ (hw.conditional_tuple hh c a)
  apply entropy_proj h d _ hh.1 hh.2.1
  intro x y hx hy eq
  exact proj x y hx hy (congrArg Prod.fst eq) (congrFun (congrArg Prod.snd eq))

end Eto.Joint

#print axioms Eto.Joint.Law.condition
#print axioms Eto.Joint.Witness.conditional_average
#print axioms Eto.Joint.Witness.conditional
#print axioms Eto.Joint.Witness.conditional_tuple
#print axioms Eto.Joint.Witness.conditional_observable
