import FiberZero
import GroupSplit

/-! # Gluing row tests of genuinely overlapping groups -/
namespace Eto.Incidence
open scoped Classical
open Eto.Support
noncomputable section
variable {G P : Type} [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]
variable {I J A : P → Type} [∀ p, Fintype (J p)] {n : ℕ}
variable (S : G → Finset P)

abbrev GroupWord (I : P → Type) (n : ℕ) (g : G) := Fin n → Label I (S g)
abbrev RowList (I : P → Type) (n : ℕ) :=
  ∀ g, GroupWord S I n g → GroupWord S I n g → ℤ

def traceOn (g : G) (d : GroupWord S I n g) : Fin n → Label I (boundary S g) :=
  fun i p => d i ⟨p.val,boundary_mem S g p.property⟩

omit [∀ p, Fintype (J p)] in
theorem other_unchanged (b : RowList S I n) (e : ∀ g, GroupWord S I n g)
    (g : G) (d d' : GroupWord S I n g) (y : Fin n → Label I (S g)ᶜ)
    (eq : traceOn S g d = traceOn S g d') :
    Overlap.others (fun h => restrictWord (S h)) b e g (splitWord I n (S g) (d,y)) =
    Overlap.others (fun h => restrictWord (S h)) b e g (splitWord I n (S g) (d',y)) := by
  refine Finset.prod_congr rfl fun h hh => congrArg (b h (e h)) ?_
  funext i p
  have hne := (Finset.mem_erase.mp hh).1
  by_cases hp : p.val ∈ S g
  · have ee := congrFun (congrFun eq i) ⟨p.val,overlaps S hne hp p.property⟩
    simpa only [restrictWord,splitWord,Equiv.coe_fn_mk,dite_eq_left hp,traceOn] using ee
  simp [restrictWord,splitWord,hp]

def piece (N : SiteMatrices I J n) (V : ∀ p,A p → J p → ℂ) (w : Grid A n)
    (a : ℂ) (x : Grid I n) :=
  a * ∏ p, imageWord (N p) (V p) (w p) (x p)

theorem piece_split (U : Finset P) (N : SiteMatrices I J n)
    (V : ∀ p,A p → J p → ℂ) (w : Grid A n) (a : ℂ) (y : Fin n → Label I Uᶜ) :
    ∃ c : ℂ, ∀ d : Fin n → Label I U,
    piece N V w a (splitWord I n U (d,y)) =
      c * imageWord (blockMap U N) (blockV U V) (restrictWord U w) d := by
  refine ⟨a * imageWord (blockMap Uᶜ N) (blockV Uᶜ V) (restrictWord Uᶜ w) y,fun d => ?_⟩
  let x := splitWord I n U (d,y)
  have h := block_image U N V w x
  have k := block_image Uᶜ N V w x
  rw [show restrictWord U x = d from split_left ..] at h
  rw [show restrictWord Uᶜ x = y from split_right ..] at k
  rw [piece,h,k,mul_right_comm,mul_assoc,Finset.prod_mul_prod_compl]

variable [∀ p,Fintype (I p)]

def tagged {D M : Type} [Fintype D] (tag : D → M) (F : D → ℂ) : Prop :=
  ∀ z, ∑ d with tag d = z, F d = 0

theorem glued (N : SiteMatrices I J n) (V : ∀ p, A p → J p → ℂ)
    (w : Grid A n) (a : ℂ) (b : RowList S I n) (e : ∀ g, GroupWord S I n g)
    (g : G) (hz : tagged (traceOn S g) (fun d =>
      (b g (e g) d : ℂ) * imageWord (blockMap (S g) N) (blockV (S g) V)
        (restrictWord (S g) w) d)) :
    Overlap.Slices (restrictWord (S g)) (restrictWord (S g)ᶜ)
      (b g (e g)) (Overlap.others (fun h => restrictWord (S h)) b e g) (piece N V w a) :=
  fiber_zero (splitWord I n (S g)) _ _ (split_left (S g)) (split_right (S g))
    (traceOn S g) _ _ _ _ (piece_split (S g) N V w a) (other_unchanged S b e g) hz

end
end Eto.Incidence
