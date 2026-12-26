module

public import QXY.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The two vertical currents have four endpoint pairs. The radial cost loses at most one vertical step. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}


def radius (x y : Coord n) := max (rad x) (rad y - 1)
def rise (x y : Coord n) : Bond n := ((x,y),true)
def j (x y : Coord n) := current 0 (tip (rise x y)) (x,y)

theorem near (x y : Coord n) :
    radius x y ≤ R (tip (rise x y) - tip (rise (0:Coord n) 0)) ∧
    radius x y ≤ R ((x,y) - tip (rise (0:Coord n) 0)) ∧
    radius x y ≤ R (tip (rise x y) - ((0,0) : Site n)) ∧
    radius x y ≤ R ((x,y) - ((0,0) : Site n)) := by
  have ht := rad_step y
  have hh := (rad_step (y-1)).1
  rw [sub_add_cancel] at hh
  simp only [radius,R,tip,rise,step,ite_true,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    sub_zero,add_zero,zero_add,add_sub_add_right_eq_sub]
  omega

theorem two_point {d s M : ℝ} (x y : Coord n) (hf : Far 0 n c (radius x y) M)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : d+s=c) :
    |timeTrace d s (j 0 0) (j x y)| ≤ (timeCost 0 c * M)^2 * part 0 n c := by
  subst c
  have h := hf.time hd hs rfl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := near x y
  exact two_currents hd hs (tip_ne (rise (0:Coord n) 0)) (tip_ne (rise x y))
    (h _ _ h₁) (h _ _ h₂) (h _ _ h₃) (h _ _ h₄)

theorem current_bound {M : ℝ} (x y : Coord n) (hc : 0 ≤ c)
    (hf : Far 0 n c (radius x y) M) :
    |QXY.response c (c • j 0 0) (c • j x y)| ≤ (c * (timeCost 0 c * M))^2 * part 0 n c ∧
    |QXY.response c (c • j x y) (c • j 0 0)| ≤ (c * (timeCost 0 c * M))^2 * part 0 n c := by
  have hu (d s : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : d+s=c) :
      |timeTrace d s (c • j 0 0) (c • j x y)| ≤ (c * (timeCost 0 c * M))^2 * part 0 n c := by
    have h := mul_le_mul_of_nonneg_left (two_point x y hf hd hs ht) (sq_nonneg c)
    simp only [timeTrace,fourTrace,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
      smul_eq_mul,abs_mul,abs_of_nonneg hc] at h ⊢
    linarith only [h]
  refine ⟨response_bound hc _ _ hu,response_bound hc _ _ ?_⟩
  intro d s hd hs ht
  rw [time_cycle]
  exact hu s d hs hd ((add_comm ..).trans ht)

end Kubo
end Half
