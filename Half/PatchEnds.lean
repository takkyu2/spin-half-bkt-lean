module

public import Half.PatchCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with the virtual neighbour sum after interchanging the two spin axes. -/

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

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}


def turnState (ρ : M X) := mask (fun _ => true) ρ

theorem turn_twice (ρ : M X) : turnState (turnState ρ) = ρ := undo ..

theorem Available.turnState {g : Net E X} {D : ℝ} (h : Available (exchange g) r D ρ) :
    Available (exchange g) r D (Polar.turnState ρ) := by
  have hh := h.reframe (fun _ => true)
  rw [swap_axes] at hh
  exact hh

theorem turn_pair (ρ : M X) (x y : X) :
    read (turnState ρ) (flipPair x y) = avg ρ (fun i => spinValue x i * spinValue y i) := by
  rw [turnState,mask_read,flipPair,map_mul,mask_s,mask_s]
  change read ρ (s x false * s y false) = _
  rw [spin_d,spin_d,diagonal_mul_diagonal,avg_read]

theorem same_ends (T : Mesh X) (j : G n ↪ X) (ρ : M X) :
    same T j ρ = ∑ b, ∑ y, (read ρ (flipPair (j y) (T b (j y))) +
      read ρ (flipPair ((T b).symm (j (y+step b))) (j (y+step b)))) / 2 := by
  refine sum_congr rfl fun b _ => ?_
  let f (x : X) := read ρ (flipPair x (T b x))
  have he : ∑ x, inBox j (T b x) * f x = ∑ y, f ((T b).symm (j (y+step b))) := by
    rw [← Equiv.sum_comp (T b).symm (fun x => inBox j (T b x) * f x)]
    simp only [Equiv.apply_symm_apply,inBox,put_sum,one_mul]
    exact (Equiv.sum_comp (Equiv.addRight (step b : G n)) (fun y => f ((T b).symm (j y)))).symm
  simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,sum_add_distrib]
  have hh : ∑ x, inBox j x * f x = ∑ y, f (j y) := by
    simp only [inBox,put_sum,one_mul]
  unfold f at hh he
  rw [hh,he]
  simp only [Equiv.apply_symm_apply]

def virtual (j : G n ↪ X) (i : State X) :=
  ∑ b, ∑ y, spins j i y * spins j i (y+step b)

theorem Patch.corr (h : Patch T j) (hd : Density ρ) :
    same T j (turnState ρ) ≤ avg ρ (virtual j) + 4*n := by
  have hh : 4*(n:ℝ) ≥ 2 * ∑ b, ∑ y, miss T j b y := by linarith [h.border_sum]
  rw [same_ends]
  apply le_trans _ (add_le_add_right hh _)
  unfold virtual
  simp only [avg_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun y _ => ?_
  let z := y + step b
  unfold miss
  split
  · rename_i he
    have hx : (T b).symm (j z) = j y := by rw [show j z = _ from he.symm,Equiv.symm_apply_apply]
    rw [hx,he,turn_pair]
    simp only [spins,mul_zero,add_zero]
    linarith
  have hb (x y : X) : |read (turnState ρ) (flipPair x y)| ≤ 1 := by
    rw [turn_pair]
    exact hd.avg_bound fun i => by simp only [abs_mul,val_abs,mul_one,le_refl]
  have h₁ := abs_le.mp (hb (j y) (T b (j y)))
  have h₂ := abs_le.mp (hb ((T b).symm (j z)) (j z))
  have h₃ := abs_le.mp (hb (j y) (j z))
  rw [turn_pair] at h₃
  unfold spins
  unfold z at *
  linarith

end Polar
end Half
