module

public import Half.CleanBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Bounds and disjointness of the signed gradients, with arbitrary sign and subset choices. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


def weight (i : Sites m l) (g : Signs n) (d : Band n) (b : Bool) (u : Sites m l) :=
  if g.2 d then spinSign g.1 * slope b (taper (size d) i) u else 0

variable {g : Signs n} {d : Band n}

theorem weight_support (hu : weight i g d b u ≠ 0) :
    4*size d ≤ rad u i ∧ rad u i ≤ 5*size d := by
  apply taper_support (b:=b) (size_pos d)
  intro he
  simp [weight,he] at hu

theorem weight_abs (i : Sites m l) (g : Signs n) (d : Band n) (b : Bool) (u : Sites m l) :
    |weight i g d b u| ≤ 1/(size d:ℝ) := by
  unfold weight
  split
  · rw [abs_mul,spin_abs,one_mul]; exact taper_slope (size_pos d) b i u
  rw [abs_zero]; positivity

theorem weight_power (i : Sites m l) (g : Signs n) (d : Band n) (b : Bool) :
    power (weight i g d b) ≤ 121 := by
  have hp : (1:ℝ) ≤ size d := by exact_mod_cast size_pos d
  have he : (0:ℝ) < size d := by linarith
  have ht : ((ball (5*size d) i).card:ℝ) ≤ (11*(size d:ℝ))^2 := by
    exact_mod_cast (ball_size (5*size d) i).trans (Nat.pow_le_pow_left
      (show 2*(5*size d)+1 ≤ 11*size d by have := size_pos d; omega) 2)
  unfold power
  rw [← sum_subset (subset_univ (ball (5*size d) i)) (by
    intro u _ hu
    have h : weight i g d b u = 0 := by
      by_contra hh
      exact hu (in_ball.mpr (rad_le.mp (weight_support hh).2))
    rw [h,zero_pow (by decide : 2 ≠ 0)])]
  apply le_trans (sum_le_sum (g:=fun _ => (1/(size d:ℝ))^2) (fun u _ => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (weight_abs ..) _))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  field_simp
  norm_num

omit [Fintype ι] in
theorem distinct_weights (h : Big n) (hf : Spread (gapSize n) f) (g : ι → Signs n)
    {p q : ι × Band n} (hp : weight (f p.1) (g p.1) p.2 b u ≠ 0)
    (hq : weight (f q.1) (g q.1) q.2 b u ≠ 0) : p = q := by
  have e := weight_support hp
  have e' := weight_support hq
  have hj : p.1 = q.1 := hf _ _ ((rad_le.mp e.2).symm.join (rad_le.mp e'.2)
    (by have := gap_room n; have := (sizes h p.2).2; have := (sizes h q.2).2; omega))
  rw [hj] at e
  refine Prod.ext hj ?_
  rcases lt_trichotomy p.2 q.2 with ht|ht|ht
  · have := separate_sizes h ht; omega
  · exact ht
  · have := separate_sizes h ht; omega


end Vortex

end Sheet
end Half
