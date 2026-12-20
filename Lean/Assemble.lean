import Estimates
import Letters
import Round
import Words

/-! Assemble a fixed train of full blocks and an exact bounded remainder. -/
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.EllipticRank.Star.Pump

namespace Eto
variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
variable {n N q r c a : ℕ} {t : X → ℤ} {u : Y → ℤ}

theorem supply_power (hu : u ≠ 0) (q : ℕ) : tpow u q ≠ 0 := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  refine Function.ne_iff.mpr ⟨fun _ => y, ?_⟩
  change u y ≠ 0 at hy
  change (∏ _ : Fin q, u y) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => hy

theorem with_remainder {I : Type} {w : I → (Fin q → X) → ℚ} {bits : ℕ}
    (D : Train bits ((c+1)*q) (tpow (fun x => (t x : ℚ)) q) w)
    (e : Split n N q r) (hacc : c*n+1+a*r ≤ (c+1)*q*N)
    (hbound : ∀ v, |tpow t r v| ≤ (2:ℤ)^(a*r)) (x : Fin n → X) :
    Error (c*n+1) (tpow (fun j => (t j : ℚ)) n x -
      (↑(tpow t r (back e x)) : ℚ) * ∑ i ∈ D.use N, message w i (front e x)) := by
  have hs : OAI.NumberTheory.RankCircuits.Modular.Small (a*r)
      (↑(tpow t r (back e x)) : ℚ) :=
    Whole.small ⟨_,rfl⟩ (by exact_mod_cast hbound (back e x))
  have d := Error.mul_left hs ((D.error N (front e x)).mono hacc)
  rw [mul_sub] at d
  rw [split_power _ e, ← cast_tpow t r, mul_comm (tpow _ N _)]
  exact d

set_option maxHeartbeats 800000 in
/-- The common full-block length and the two finite lists precede all
powers and seed partitions. Only finitely many tail lengths are used. -/
theorem of_nonzero [Fintype S] [Fintype X] [Fintype Y]
    (hu : u ≠ 0) (cmp : Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ))) :
    Blocked L t M u := by
  classical
  intro c R b _ hR _
  obtain ⟨m,hm⟩ := eventually_atTop.1 (punch cmp (c+1) (2*R))
  obtain ⟨q,hqm,hdiv⟩ := EtoB2.exists_common b m
  have hq : 0 < q := by omega
  obtain ⟨Q,hQ⟩ := hm q hqm.le
  choose d z hz hw using fun i => letter_res (supply_power hu q) (Q.valid i)
  choose f g hg ht diag using fun r => tail_res (tpow t r) (L.pow r)
    (M := M.pow r) (supply_power hu r)
  obtain ⟨a,ha⟩ := (fit t).exists
  obtain ⟨h,⟨hd,hz'⟩,htail⟩ :=
    ((bounded d z).and (all_tails (b*q) f g)).exists
  let A : Palette L M u q := ⟨Q.I, z, hz⟩
  let T : ∀ r, Palette L M u r := fun r => ⟨Fin r → X, g r, hg r⟩
  have hunit (i x : Fin 0 → X) : g 0 i x = 1 := by
    obtain ⟨y,hy⟩ := diag 0 i
    rw [Subsingleton.elim x i, hy]
    change (∏ k : Fin 0, u (y k)) = 1
    exact Finset.prod_of_isEmpty _
  let l := 2*h+1
  refine ⟨q,c+3*l+4,hq,A,T,hunit,?_⟩
  filter_upwards [eventually_ge_atTop (2*R*a*(b*q)),
    eventually_ge_atTop ((c+a+1)*(b*q)+1), eventually_gt_atTop 0] with n h₁ h₂ hn
  intro σ hσ
  obtain ⟨N,r,e,hr,he,hseed⟩ := EtoB2.regroup hq hdiv σ hσ
  obtain ⟨hmass,hacc,hN⟩ := budgets hR hq hQ hr he h₁ h₂
  obtain ⟨hf,hg'⟩ := htail r hr
  let W := ↥(Q.train.use N) × (Fin r → X)
  let coeff (p : W) : ℚ := (∏ k, d (p.1.val k)) * f r p.2
  let val (p : W) := word e A (T r) p.1.val p.2
  have hc : Fintype.card W ≤ 2^(n/R) :=
    word_card (Q.train.use N) (Q.train.card N) (ha r).1 hmass
  have hc' : Fintype.card W ≤ 2^(l*n) := by
    refine hc.trans (pow_le_pow_right₀ one_le_two ((Nat.div_le_self ..).trans ?_))
    exact Nat.le_mul_of_pos_left _ (by unfold l; omega)
  have hval (p : W) (x : Fin n → X) : |val p x| ≤ (2:ℤ)^(l*n) :=
    combined hn hN (fun i => z (p.1.val i) (front e x i)) (g r p.2 (back e x))
      (fun i => hz' _ _) (hg' _ _)
  have hcoeff (p : W) : |coeff p| ≤ (2:ℚ)^(l*n) :=
    combined hn hN (fun i => d (p.1.val i)) (f r p.2) (fun i => hd _) (hf _)
  have herror (x : Fin n → X) : Error (c*n+1)
      (tpow (fun j => (t j : ℚ)) n x - ∑ p : W, coeff p * val p x) := by
    have h := with_remainder Q.train e hacc (ha r).2 x
    rw [expansion e x (Q.train.use N) Q.w d z (f r) (g r) t hw (ht r)] at h
    exact h
  obtain ⟨k,hk,herr⟩ := round_sum n c l hn val coeff _ hc' hval hcoeff herror
  exact ⟨N,r,e,hr,he,hseed,W,inferInstance,fun p => p.1.val,Prod.snd,
    (c+2*l+2)*n,k,hc,Nat.mul_le_mul_right n (by omega),hk,herr⟩

end Eto
