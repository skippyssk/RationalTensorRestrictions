import SpliceBall
import SpareLift
import BallPower

/-! # Realizing a weighted witness with coefficients in {−1,0,1} -/

namespace Eto.PermTest
open Trains Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
  {I J : P → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  [∀ p, Nonempty (I p)] [∀ p, Nonempty (J p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ}
  {d q a b k s : ℕ}

abbrev padType (I J : P → Type) [∀ p,Fintype (I p)] :=
  Padded J (Extra (letters I))

def spareBits (I J : P → Type) [∀ p,Fintype (I p)] [∀ p,Fintype (J p)] :=
  letters I + letters (padType I J)

theorem BallWitness.signs {g : GroupAt P (b+b) → ℤ}
    (h : BallWitness t u q k g)
    (hq : 0 < q) (hb : 2^(liftCost a (spareBits I J)*q) ≤ b)
    (hg : ∀ σ, |g σ| ≤ (2:ℤ)^(a*q*(b+b))) :
    ∃ G : GroupAt P ((b+b)+(b+b)) → ℤ,
      BallWitness t u q k G ∧ ∀ σ, |G σ| ≤ 1 := by
  let U := Words I q × Words (padType I J) q
  have hu : Fintype.card U ≤ (2:ℕ)^(spareBits I J*q) := by
    unfold U spareBits
    rw [Fintype.card_prod,add_mul,pow_add 2 (letters I*q)]
    exact Nat.mul_le_mul (degree_le I q) (degree_le (padType I J) q)
  choose w bound test using fun σ => spare_lift U hq hb hu (g σ) (hg σ)
  have op (σ) : actsAs U (w σ) (g σ) := test σ
  let xi : Words I q := Classical.choice inferInstance
  let xj : Words (padType I J) q := Classical.choice inferInstance
  refine ⟨spliceSum w, ⟨blind_spares h.1 ?_, detect_spares ?_ h.2⟩, spliceSum_bound bound⟩
  · intro σ
    exact (op σ).map (fun v => (xi,v)) Prod.snd fun _ => rfl
  · intro σ
    exact (op σ).map (fun v => (v,xj)) Prod.fst fun _ => rfl

/-- Any weighted witness of coefficient cost a on any number of slots
gives a signed witness at an explicit multiple of the original degree. -/
theorem BallWitness.signed_power {g : GroupAt P d → ℤ}
    (h : BallWitness t u q (q*d/s) g)
    (hs : 0 < s) (hq : 0 < q) (hd : 0 < d)
    (hg : ∀ σ, |g σ| ≤ (2:ℤ)^(a*q*d)) :
    ∃ D : ℕ, 0 < D ∧ D = d * 2^(liftCost a (spareBits I J)*q) * 4 ∧
      ∃ G : GroupAt P D → ℤ,
        BallWitness t u q (q*D/(2*s)) G ∧ ∀ σ, |G σ| ≤ 1 := by
  let n := 2^(liftCost a (spareBits I J)*q)
  have hn : 0 < n := by unfold n; positivity
  let b := d*n
  have hb : n ≤ b := Nat.le_mul_of_pos_left _ hd
  have hb' : 0 < b := hn.trans_le hb
  obtain ⟨G,hG,gG⟩ : ∃ G : GroupAt P (b+b) → ℤ, BallWitness t u q (q*(b+b)/s) G ∧
      ∀ σ, |G σ| ≤ (2:ℤ)^(a*q*(b+b)) := by
    have hpow := h.power hs (show 0 < n+n by positivity) hg
    rw [Nat.mul_add d n n] at hpow
    exact hpow
  refine ⟨(b+b)+(b+b),by positivity,by change (b+b)+(b+b) = b*4; omega,?_⟩
  have eq : q*((b+b)+(b+b))/(2*s) = q*(b+b)/s := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_add q (b+b) (b+b)]
    rw [show (q*(b+b)+q*(b+b))/2 = q*(b+b) by omega]
  rw [eq]
  exact hG.signs hq hb gG

end
end Eto.PermTest

#print axioms Eto.PermTest.BallWitness.signs
#print axioms Eto.PermTest.BallWitness.signed_power
