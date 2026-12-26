module

public import Half.RingWitness
public import Half.FullField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Joint exponential bound for the last alternative, using only previously paid corrected layers. -/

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


theorem reward_cost (h : Big n)
    (ht : ∀ b, Tame (prob hr m l (Label K)) (tally (lag n) b) (limitSize (lag n))
      (shape ρ m l) (1/10^200))
    (hf : Spread (gapSize n) f) (g : ι → Signs n) :
    (prob hr m l (Label K)).Cost (fun z => 10^40 * reward f g z)
      (n*(Fintype.card ι:ℝ)+shape ρ m l) := by
  let F (b : Bool) : Photo a K m l → ℝ := test (tally (lag n) b) ((2*10^40:ℝ) • profile f g b)
  let C := n*(Fintype.card ι:ℝ)+shape ρ m l
  have he (b : Bool) : (prob hr m l (Label K)).Cost (F b) C := by
    have hu : Capped (profile f g b) (1/(2:ℝ)^(n/2)) := fun u => (profile_at h hf g b u).1
    refine ((ht b).scaled (2*10^40) hu (by
      rw [abs_of_pos (by positivity),← mul_div_assoc,mul_one]; exact lag_limit h)).weaken ?_
    unfold C
    linarith only [profile_power h hf g b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
  refine Mass.holder _ (fun _ : Bool => 1/2) (fun _ => by norm_num)
    (by rw [Fintype.sum_bool]; norm_num) F (fun _ => C) he ?_ ?_
  · intro z
    rw [Fintype.sum_bool]
    unfold F reward
    rw [test_smul,test_smul]
    exact le_of_eq (by ring)
  rw [Fintype.sum_bool]; unfold C; exact le_of_eq (by ring)

theorem isolated_rare (h : Big n) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l)
    (ht : ∀ b, Tame (prob hr m l (Label K)) (tally (lag n) b) (limitSize (lag n))
      (shape ρ m l) (1/10^200)) :
    Rare (prob hr m l (Label K)) (isolated n) (gapSize n) (shape ρ m l) (demand n) := by
  intro ι _ f hf
  refine select _ (signs_exp h) _
    (fun g z => (n:ℝ)/100*Fintype.card ι ≤ reward f g z)
    (fun z hz => reward_choice h hm hl z hz) (D:=10^35*n) ?_ ?_
  · intro g
    refine ((reward_cost h ht hf g).markov (a:=10^40*(n/100*Fintype.card ι))
      (fun _ hw => mul_le_mul_of_nonneg_left hw (by norm_num))).trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]
  unfold demand
  linarith only [Nat.cast_nonneg (α:=ℝ) n]


end Vortex

end Sheet
end Half
