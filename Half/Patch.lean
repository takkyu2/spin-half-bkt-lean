module

public import Half.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Embedded periodic test squares. Only outgoing endpoints can disagree with a virtual square. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes


variable [NeZero n] {T : Mesh X} {j : G n ↪ X}

def miss (T : Mesh X) (j : G n ↪ X) (b : Bool) (y : G n) : ℝ :=
  if T b (j y) = j (y + step b) then 0 else 1

structure Patch (T : Mesh X) (j : G n ↪ X) : Prop where
  neighbor : ∀ b y z, T b (j y) = j z → z = y + step b
  border : ∀ b, ∑ y, miss T j b y ≤ n

omit [Fintype X] [NeZero n] in
theorem miss_nn (T : Mesh X) (j : G n ↪ X) (b : Bool) (y : G n) : 0 ≤ miss T j b y := by
  unfold miss; split <;> norm_num

omit [Fintype X] in
theorem Patch.border_sum (h : Patch T j) :
    ∑ b, ∑ y, miss T j b y ≤ 2*n := by
  rw [Fintype.sum_bool]; linarith [h.border true,h.border false]

omit [Fintype X] in
theorem Patch.jump (h : Patch T j) (i : State X) :
    norm2 (Modes.jump (spins j i) (exits T j i)) ≤ 8*n := by
  refine le_trans ?_ (show 4 * (∑ b, ∑ y, miss T j b y) ≤ 8*n by linarith [h.border_sum])
  simp only [norm2,Finset.mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun y _ => ?_
  simp only [Modes.jump,spins,exits,miss]
  split
  · rename_i he; simp [he]
  have he := abs_sub (spinValue (j (y+step b)) i) (spinValue (T b (j y)) i)
  rw [val_abs,val_abs] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  linarith

def inBox (j : G n ↪ X) := put j (fun _ => 1)

omit [Fintype X] in
theorem put_phi_sq (j : G n ↪ X) (k : G n) (x : X) :
    ∑ t, (put j (φ k t) x)^2 = inBox j x := by
  by_cases he : ∃ y, j y = x
  · obtain ⟨y,rfl⟩ := he
    simp only [inBox,put_here,phi_norm]
  push Not at he
  simp [inBox,put_out _ he]

omit [Fintype X] in
theorem Patch.put_phi_adj (h : Patch T j) (k : G n) (x : X) (b : Bool) :
    ∑ t, put j (φ k t) x * put j (φ k t) (T b x) =
      inBox j x * inBox j (T b x) * axis k b := by
  by_cases he : ∃ y, j y = x
  · obtain ⟨y,rfl⟩ := he
    by_cases h' : ∃ z, j z = T b (j y)
    · obtain ⟨z,hz⟩ := h'
      have hh := h.neighbor b y z hz.symm
      rw [← hz,hh]
      simp only [put_here,inBox,phi_adj,one_mul]
    push Not at h'
    simp [inBox,put_out _ h']
  push Not at he
  simp [inBox,put_out _ he]

end Polar
end Half
