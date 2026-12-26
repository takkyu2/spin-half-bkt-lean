module

public import Half.Taper
public import Half.PhotoCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Summation by parts on the torus for the corrected lifts of both link directions. -/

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


open Modes (dir)

theorem weighted_shift (φ F : Sites m l → ℝ) (b : Bool) :
    ∑ u, φ u * F (u+dir b) = ∑ u, φ (u-dir b) * F u := by
  have he := Equiv.sum_comp (Equiv.addRight (dir b)) (fun u : Sites m l => φ (u-dir b) * F u)
  change (∑ x, φ (x+dir b-dir b)*F (x+dir b)) = _ at he
  refine Eq.trans (sum_congr rfl fun x _ => ?_) he
  rw [add_sub_cancel_right]

theorem integrate_curl (z : Photo a K m l) (n : ℕ) (φ : Sites m l → ℝ) :
    (∑ u, slope false φ u * tally n false z u) +
    (∑ u, slope true φ u * tally n true z u) =
      ∑ u, φ u * (4*(survivor n z u:ℝ)) := by
  simp only [← tally_curl,slope,Bool.false_eq_true,↓reduceIte,sub_mul,mul_add,mul_sub,
    sum_sub_distrib,sum_add_distrib]
  rw [weighted_shift φ (tally n true z),weighted_shift φ (tally n false z)]
  ring

def spinSign (b : Bool) : ℝ := if b then -1 else 1
theorem spin_abs (b : Bool) : |spinSign b| = 1 := by cases b <;> norm_num [spinSign]

theorem aligned {d e : ℤ} (hd : d ≠ 0) (he : Alike d e) :
    0 ≤ spinSign (decide (d < 0)) * (e:ℝ) := by
  unfold Alike at he
  unfold spinSign
  split <;> simp_all only [decide_eq_true_eq,not_lt,neg_one_mul,one_mul,Left.nonneg_neg_iff]
    <;> norm_cast <;> omega

theorem aligned_self {d e : ℤ} (hd : d ≠ 0) (he : Alike d e) (he' : e ≠ 0) :
    1 ≤ spinSign (decide (d < 0)) * (e:ℝ) := by
  have h := aligned hd he
  rw [← abs_of_nonneg h,abs_mul,spin_abs,one_mul]
  exact_mod_cast (show 1 ≤ |e| by have := abs_pos.mpr he'; omega)


end Vortex

end Sheet
end Half
