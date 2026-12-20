import Slack

/-! # Exact asymptotic restriction from a cycle by one open tensor at each power -/
namespace Eto.RingNet
open Filter
variable {m : ℕ} {I : Fin (m+1) → Type} [∀ p,Fintype (I p)]

def TraceRate (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    (x : (∀ p,I p) → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp (ε*n) ∧
      Slack (I := fun p => Fin n → I p) (Fin n → E) t (powered n x)

theorem trace_rate_iff (E : Type) [Fintype E] [DecidableEq E] [Inhabited E]
    (x : (∀ p,I p) → ℚ) :
    ExactRestriction (J := fun _ => E × E) x (wire m E) ↔ TraceRate E x := by
  rw [exact_images]
  constructor
  · intro h ε he
    filter_upwards [h ε he] with n hn
    obtain ⟨W,inst,X,count,terms,eq⟩ := hn
    refine ⟨max 1 (Fintype.card W), le_max_left _ _, ?_, ?_⟩
    · rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_exp (by positivity)) count
    · rw [funext eq]
      exact slack_sum X terms
  · intro h ε he
    let δ := ε / ((m+1:ℕ) : ℝ)
    filter_upwards [h δ (by unfold δ; positivity)] with n hn
    obtain ⟨t,ht,count,sl⟩ := hn
    obtain ⟨W,inst,X,size,terms,eq⟩ := split_slack ht sl
    refine ⟨W,inst,X,?_,terms,eq⟩
    calc
      _ ≤ (t:ℝ)^(m+1) := by exact_mod_cast size
      _ ≤ Real.exp (δ*n)^(m+1) := pow_le_pow_left₀ (by positivity) count _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        unfold δ
        field_simp

end Eto.RingNet
