module

public import Half.Flips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Commuting Pauli-X words and their action on rectangular thermal traces. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix

variable {X Y E F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype F] {g : Net E X} {h : Net F Y}

def px (x : X) := siteSpin 0 x false + siteSpin 0 x true

theorem px_star (x : X) : (px x)ᴴ = px x := by
  rw [px,conjTranspose_add,siteSpin_adjoint,siteSpin_adjoint,Bool.not_false,Bool.not_true,add_comm]

theorem px_mirror (x : X) : Mirror (reflectSpin 0 X) (px x) (px x) := by
  have h := (mirror_spin 0 x false).add (mirror_spin 0 x true)
  rw [Bool.not_false,Bool.not_true,add_comm (siteSpin 0 x true)] at h
  exact h

theorem ladder_zero : ladderC 0 * ladderC 0 = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_cases h : ladderC 0 i k = 0
  · rw [h,zero_mul]
  have : ladderC 0 k j = 0 := by
    by_contra he
    have hi := i.isLt
    have := ladderC_ne h
    have := ladderC_ne he
    omega
  rw [this,mul_zero]

theorem px_twice (x : X) : px x * px x = 1 := by
  have hh : (ladderC 0)ᵀ * (ladderC 0)ᵀ = 0 := by rw [← transpose_mul,ladder_zero,transpose_zero]
  have hu : siteSpin 0 x false * siteSpin 0 x false = 0 := by
    change atSlot x (ladderC 0) * atSlot x (ladderC 0) = _
    rw [← map_mul,ladder_zero,map_zero]
  have hd : siteSpin 0 x true * siteSpin 0 x true = 0 := by
    change atSlot x (ladderC 0)ᵀ * atSlot x (ladderC 0)ᵀ = _
    rw [← map_mul,hh,map_zero]
  rw [px,add_mul,mul_add,mul_add,hu,hd,zero_add,add_zero,slot_car]

theorem px_comm (x y : X) : px x * px y = px y * px x := by
  by_cases h : x = y
  · rw [h]
  simp only [px,add_mul,mul_add,commuteSpin h]
  abel

def xword : List X → SpinMat 0 X
  | [] => 1
  | x::w => px x * xword w

theorem xword_mul (u v : List X) : xword (u++v) = xword u * xword v := by
  induction u with
  | nil => simp [xword]
  | cons _ _ h => simp only [List.cons_append,xword,h,mul_assoc]

theorem xword_comm_pt (x : X) (w : List X) : px x * xword w = xword w * px x := by
  induction w with
  | nil => simp [xword]
  | cons y w h => rw [xword,← mul_assoc,px_comm,mul_assoc,h,← mul_assoc]

theorem xword_comm (v w : List X) : xword v * xword w = xword w * xword v := by
  induction v with
  | nil => simp [xword]
  | cons y v h => rw [xword,mul_assoc,h,← mul_assoc,xword_comm_pt,mul_assoc]

theorem xword_star (w : List X) : (xword w)ᴴ = xword w := by
  induction w with
  | nil => simp [xword]
  | cons y w h => rw [xword,conjTranspose_mul,px_star,h,xword_comm_pt]

theorem xword_twice (w : List X) : xword w * xword w = 1 := by
  induction w with
  | nil => simp [xword]
  | cons y w h => rw [xword,mul_assoc,← mul_assoc (xword w),← xword_comm_pt,mul_assoc (px y)
                        (xword w),h,mul_one,px_twice]

theorem xword_rename (e : X ≃ Y) (w : List X) :
    renameMat (renameSites (Digit 0) e) (xword w) = xword (w.map e) := by
  induction w with
  | nil => simp [xword]
  | cons y w h => simp only [xword,map_mul,h,List.map_cons,px,map_add,siteSpin,rename_slot]

def obs (c : ℝ) (g : Net E X) (A : SpinMat 0 X) := (exp (energy c g) * A).trace.re

theorem Match.observe {e : X ≃ Y} (k : Match e g h) (c : ℝ) (A : SpinMat 0 X) :
    obs c g A = obs c h (renameMat (renameSites (Digit 0) e) A) := by
  rw [obs,obs,← rename_trace (renameSites (Digit 0) e),map_mul,rename_exp,k.energy_map]

abbrev Lattice := ℕ × ℕ
abbrev Pattern := List Lattice
def atRect (n p : ℕ) (z : Lattice) : Rect n p := (↑z.1,↑z.2)
def mat (n p : ℕ) (w : Pattern) := xword (w.map (atRect n p))
def Fits (r : ℕ) (w : Pattern) := ∀ z ∈ w, z.1 < r
def turnWord (w : Pattern) := w.map Prod.swap

theorem mat_mul (n p : ℕ) (v w : Pattern) : mat n p (v++w) = mat n p v * mat n p w := by
  rw [mat,List.map_append,xword_mul]; rfl

theorem mat_swap (n p : ℕ) (w : Pattern) :
    renameMat (renameSites (Digit 0) (Equiv.prodComm (Coord n) (Coord p))) (mat n p w) =
      mat p n (turnWord w) := by
  rw [mat,xword_rename,List.map_map,mat,turnWord,List.map_map]
  rfl

end Half
