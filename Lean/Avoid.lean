import LongChain
import Pivot
import Compress

/-! # Counting tables that defeat every allowed choice of filters

At each cell the possible colors label k+1 affine equations. These
cannot all hold together. After compressing the constraints, enumerate
every choice of the filters and of the equations that determine a solution.
-/
namespace Eto.Hidden

variable {D A : Type} [Fintype D] [Fintype A] {k n r : ℕ}

theorem avoid (U : D → A × Fin (k+1) → Fin r → ℚ)
    (missing : ∀ d x c, ∃ i, U d (x,i) ⬝ᵥ c ≠ 1)
    (count : Fintype.card D * (Fintype.card A * (k+1)+1)^r * k^Fintype.card A <
      (k+1)^Fintype.card A) :
    ∃ C : A → Fin (k+1), ∀ d c, ¬ ∀ x, U d (x,C x) ⬝ᵥ c = 1 := by
  classical
  let Code := D × (Fin r → Option (A × Fin (k+1)))
  let Allows (z : Code) (x : A) (i : Fin (k+1)) :=
    U z.1 (x,i) ⬝ᵥ solve (U z.1) z.2 = 1
  let T (z : Code) := ∀ x : A, {i // Allows z x i}
  have card (z : Code) : Fintype.card (T z) ≤ k^Fintype.card A := by
    unfold T
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _ : A, k := by
        apply Finset.prod_le_prod
        intro x _
        obtain ⟨i,hi⟩ := missing z.1 x (solve (U z.1) z.2)
        have h := Fintype.card_subtype_lt (p := Allows z x) (x := i) hi
        rw [Fintype.card_fin] at h
        exact Nat.le_of_lt_succ h
      _ = _ := by simp
  let decode (s : Σ z, T z) (x : A) := (s.2 x).val
  have fail : ¬ Function.Surjective decode := by
    intro h
    apply count.not_ge
    have lower := Fintype.card_le_of_surjective decode h
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at lower
    refine lower.trans ((Finset.sum_le_sum (fun z _ => card z)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Code,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_option,Fintype.card_fin,le_refl]
  unfold Function.Surjective at fail
  obtain ⟨C,hC⟩ := not_forall.mp fail
  refine ⟨C,fun d c ok => ?_⟩
  obtain ⟨a,ha⟩ := compress (U d) (Set.range fun x => (x,C x)) c (by
    rintro _ ⟨x,rfl⟩
    exact ok x)
  exact hC ⟨⟨(d,a), fun x => ⟨C x,ha _ (Set.mem_range_self x)⟩⟩,rfl⟩

theorem forbidden (hn : 0 < n) (j : Fin r → Fin k) (g c : Fin r → ℚ) :
    ∃ i : Fin (k+1), (fun w => g w * (Chain.row n (j w) i : ℚ)) ⬝ᵥ c ≠ 1 := by
  by_contra! he
  obtain ⟨e,hz,ne⟩ := Chain.long n hn (id : Fin (k+1) → _) Function.surjective_id
  have z : ∑ i, (e i : ℚ) = 0 := by
    calc
      _ = ∑ i, (e i : ℚ) * ((fun w => g w * (Chain.row n (j w) i : ℚ)) ⬝ᵥ c) :=
        Finset.sum_congr rfl fun i _ => by rw [he i,mul_one]
      _ = ∑ w, g w * (∑ i, (e i : ℚ) * (Chain.row n (j w) i : ℚ)) * c w := by
        simp only [dotProduct,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := Finset.sum_eq_zero fun w _ => by
        have h : ∑ i, (e i : ℚ) * (Chain.row n (j w) i : ℚ) = 0 := by
          exact_mod_cast hz (j w)
        rw [h,mul_zero,zero_mul]
  exact ne (by exact_mod_cast z)

end Eto.Hidden
