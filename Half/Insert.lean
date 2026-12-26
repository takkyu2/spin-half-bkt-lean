module

public import Half.Sheets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of the unnormalized equal-time two-point function across a double cover. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {g : Net E X} {c : ℝ}

theorem plain_energy (g : Net E X) (c : ℝ) :
    renameMat (fuse X (Digit 0)) (energy c (cover g (plainSheets E))) =
      duplicated false (energy c g) + duplicated true (energy c g) := by
  have he : neutral (E × Bool) = separateTags (neutral E) (neutral E) := by
    funext a; simp [separateTags,neutral]
  rw [energy,he,fuse_network,plain_network]
  rfl

theorem plain_bond (x y : X) :
    renameMat (fuse X (Digit 0)) (bond (x,false) (y,false)) = duplicated false (bond x y) := by
  simp only [bond,siteSpin,map_mul,map_add,fuse_slot]

theorem plain_num (hg : NoLoop g) (c : ℝ) (x y : X) :
    numerator c (cover g (plainSheets E)) (x,false) (y,false) = totalZ c g * numerator c g x y := by
  let A := exp (energy c g)
  have he : (totalZ c g:ℂ) = A.trace := netZ_complex _ _ hg (neutral_paired E)
  rw [numerator,← rename_trace (fuse X (Digit 0)),map_mul,rename_exp,plain_energy,plain_bond,
    Matrix.exp_add_of_commute _ _ (dup_comm (energy c g) (energy c g)),← dup_exp,← dup_exp]
  change (duplicated false A * duplicated true A * duplicated false (bond x y)).trace.re = _
  rw [mul_assoc,← dup_comm,← mul_assoc,← map_mul,dup_trace,← he,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  rfl

theorem cover_num (hg : NoLoop g) (hc : 0 ≤ c) (s : E → Bool) (x y : X × Bool) :
    numerator c (cover g s) x y ≤ totalZ c g * numerator c g x.1 y.1 := by
  have h (u v : X) (t : Bool) :
      numerator c (cover g s) (u,false) (v,t) ≤ totalZ c g * numerator c g u v := by
    have hd := (dom_energy hc g s).heat (dom_both u v t)
    rw [both_num,both_num,plain_num hg] at hd
    exact le_of_mul_le_mul_left hd (by norm_num)
  rcases x with ⟨u,_|_⟩
  · exact h u y.1 y.2
  rw [(deck g s).num c]
  exact h u y.1 (!y.2)

end Half
