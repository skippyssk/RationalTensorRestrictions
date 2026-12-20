import BallExpand
import BallColor
import BallPack

/-! Pointwise multiplicity tests at a fixed padded supply.
Both tests keep the original number of layers and differ only in height. -/
namespace Eto.PermTest
open Trains Finset Filter OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P]
  {I J : P → Type} [∀ p,Fintype (I p)]
  {t : Entry I → ℤ} {u : Entry J → ℤ} {q d s : ℕ}

theorem BallWitness.witness {g : GroupAt P d → ℤ}
    (hs : 0 < s) (hq : 2*s ≤ q) (hd : Band I q d)
    (w : BallWitness t u q (q*d/s) g) :
    Witness t u q (2^(q/(2*s))) (d/(2*s)) g := by
  refine ⟨?_,w.2⟩
  intro C fC c hc b y
  obtain ⟨S,z,cost,code⟩ := pack_sparse (by omega) hq hd.2 c hc
  rw [show 2*s/2 = s by omega] at cost
  exact w.1.test c S z cost code b y

variable [∀ p,Fintype (J p)] [∀ p,Nonempty (I p)]

theorem eventually_ballWitness (I J : P → Type) [∀ p,Fintype (I p)]
    [∀ p,Fintype (J p)] [∀ p,Nonempty (I p)]
    {r : ℕ} (hr : 0 < r) :
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ q : ℕ in atTop, ∀ d : ℕ, Band I q d →
      ∀ (g : GroupAt P d → ℤ) (t : Entry I → ℤ) (u : Entry J → ℤ),
        Witness t u q (2^(q/r)) (d/r) g → BallWitness t u q (q*d/s) g := by
  obtain ⟨s,hs,he⟩ := eventually_ballBlind (Extra (letters I)) J hr
  refine ⟨s,hs,?_⟩
  filter_upwards [he] with q hq d hd g t u w
  exact ⟨hq d (lt_of_lt_of_le (show 0 < degree I q from Fintype.card_pos) hd.1)
    g u w.1,w.2⟩

theorem boundedBand_iff_balls : BoundedBand t u ↔ BoundedBalls t u := by
  constructor
  · intro h s a hs
    filter_upwards [h (2*s) a (by omega),eventually_ge_atTop (2*s)] with q hb hq d hd g w
    exact hb d hd g (w.witness hs hq hd)
  · intro h r a hr
    obtain ⟨s,hs,he⟩ := eventually_ballWitness I J hr
    filter_upwards [h s a hs,he] with q hb go d hd g w
    exact hb d hd g (go d hd g t u w)

theorem fullBand_iff_balls : FullBand t u ↔ FullBalls t u := by
  constructor
  · intro h s hs
    filter_upwards [h (2*s) (by omega),eventually_ge_atTop (2*s)] with q hb hq d hd
    rintro ⟨g,w⟩
    exact hb d hd ⟨g,w.witness hs hq hd⟩
  · intro h r hr
    obtain ⟨s,hs,he⟩ := eventually_ballWitness I J hr
    filter_upwards [h s hs,he] with q hb go d hd
    rintro ⟨g,w⟩
    exact hb d hd ⟨g,go d hd g t u w⟩

variable [Nonempty P]

theorem dyadic_iff_balls :
    Dyadic (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ BoundedBalls t u :=
  dyadic_iff_boundedBand.trans boundedBand_iff_balls

variable [∀ p,Nonempty (J p)]

theorem exact_iff_balls :
    ExactRestriction (fun i => (t i : ℚ)) (fun j => (u j : ℚ)) ↔ FullBalls t u :=
  exact_iff_fullBand.trans fullBand_iff_balls

def BallUpgrade (I J : P → Type) [∀ p,Fintype (I p)] : Prop :=
  ∀ (t : Entry I → ℤ) (u : Entry J → ℤ), BoundedBalls t u → FullBalls t u

omit [Nonempty P] [∀ p,Nonempty (J p)] in
theorem upgrade_iff_ballUpgrade : Upgrade I J ↔ BallUpgrade I J := by
  constructor
  · exact fun h t u x => fullBand_iff_balls.mp (h t u (boundedBand_iff_balls.mpr x))
  · exact fun h t u x => fullBand_iff_balls.mpr (h t u (boundedBand_iff_balls.mp x))

theorem q47_iff_ballUpgrade :
    (∀ (x : Entry I → ℚ) (y : Entry J → ℚ),
      Dyadic x y ↔ ExactRestriction x y) ↔ BallUpgrade I J :=
  q47_iff_upgrade.trans upgrade_iff_ballUpgrade

end
end Eto.PermTest

#print axioms Eto.PermTest.BallWitness.witness
#print axioms Eto.PermTest.eventually_ballWitness
#print axioms Eto.PermTest.boundedBand_iff_balls
#print axioms Eto.PermTest.fullBand_iff_balls
#print axioms Eto.PermTest.dyadic_iff_balls
#print axioms Eto.PermTest.exact_iff_balls
#print axioms Eto.PermTest.upgrade_iff_ballUpgrade
#print axioms Eto.PermTest.q47_iff_ballUpgrade
