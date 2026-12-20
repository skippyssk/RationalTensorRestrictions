import RingBase
import Rigid
import RingBudget

/-! # Exact colors of progression words on a cycle

The color is a leftover label and the squared norm of the increment.
All interior and wrap-around equalities use the very same edge labels.
-/
namespace Eto.RingNet
open Filter
noncomputable section
variable {m h b t : ℕ}

abbrev Box (h b : ℕ) := Fin h → Fin b
def coord (x : Box h b) (j : Fin h) : ℤ := (x j).val

theorem coord_inj : Function.Injective (coord (h := h) (b := b)) := by
  intro x y he
  funext j
  apply Fin.ext
  have h1 := congrFun he j
  unfold coord at h1
  exact_mod_cast h1

def normTag (y : Box h b) : Fin (h*b^2+1) :=
  ⟨∑ j, (y j).val^2, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _j : Fin h, b^2 := Finset.sum_le_sum fun j _ =>
        Nat.pow_le_pow_left (y j).isLt.le 2
      _ = _ := by simp)⟩

def point (a y : Box h b) (i : Fin (m+1)) : Box h ((m+1)*b) :=
  fun j => ⟨(a j).val + i.val * (y j).val,by
    have h2 := Nat.mul_le_mul (Nat.le_of_lt_succ i.isLt) (y j).isLt.le
    rw [Nat.add_mul,one_mul]
    omega⟩

theorem color_code {D E : Type} [Fintype D] [Fintype E]
    (hm : 0 < m) (room : ((m+1)*b)^h ≤ Fintype.card E)
    (cap : Fintype.card D ≤ t * (b^h * b^h)) :
    Code m D E (t * (h*b^2+1)) := by
  classical
  obtain ⟨F⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card (Fin t × Box h b × Box h b) by
      simpa [Fintype.card_fun,Box] using cap)
  obtain ⟨G⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Box h ((m+1)*b)) ≤ Fintype.card E by
      simpa [Box,Fintype.card_fun] using room)
  let col (d : D) := finProdFinEquiv ((F d).1,normTag (F d).2.2)
  let lab (d : D) (i : Fin (m+1)) := G (point (F d).2.1 (F d).2.2 i)
  refine ⟨col,lab,?_⟩
  intro x hc eq
  have pair (i) := finProdFinEquiv.injective (hc i)
  let a (i) := (F (x i)).2.1
  let y (i) := (F (x i)).2.2
  have normEq (i) : ∑ j, (coord (y i) j)^2 = ∑ j, (coord (y 0) j)^2 := by
    have et : normTag (y i) = normTag (y 0) := congrArg Prod.snd (pair i)
    have ev := congrArg Fin.val et
    simp only [normTag] at ev
    simp only [coord]
    exact_mod_cast ev
  have glue (i : Fin (m+1)) : let k := finRotate (m+1) i
                               ∀ j, coord (a i) j + (k.val:ℤ)*coord (y i) j =
                                 coord (a k) j + (k.val:ℤ)*coord (y k) j := by
    dsimp
    intro j
    have ev := congrArg Fin.val (congrFun (G.injective (eq i)) j)
    simp only [point] at ev
    simp only [coord,a,y]
    exact_mod_cast ev
  intro i
  obtain ⟨ea,ey⟩ := rigid hm (fun j => coord (a j)) (fun j => coord (y j)) normEq glue i
  exact F.injective (Prod.ext (Prod.mk.inj (pair i)).1
    (Prod.ext (coord_inj ea) (coord_inj ey)))

theorem codes (hm : 0 < m) (D E : Type) [Fintype D] [Fintype E]
    (hq : 2 ≤ Fintype.card E) (hd : Fintype.card D ≤ (Fintype.card E)^2)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : ℕ, (c : ℝ) ≤ Real.exp (ε*n) ∧
      Code m (Fin n → D) (Fin n → E) c := by
  filter_upwards [budget (m+1) _ (by omega) hq he] with n hn
  obtain ⟨h,b,t,_,room,cap,cost⟩ := hn
  refine ⟨_,cost,color_code hm ?_ ?_⟩
  · simpa only [Fintype.card_fun,Fintype.card_fin] using room
  simpa only [Fintype.card_fun,Fintype.card_fin] using (Nat.pow_le_pow_left hd n).trans cap

end
end Eto.RingNet
