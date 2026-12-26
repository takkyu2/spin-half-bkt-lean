module

public import Half.ColorCost
public import Half.ViewValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Counting all possible support sites of the correction without a per-event loss. -/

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


def active (k : ℕ) (i : Sites m l) (z : Photo a K m l) : Prop := survivor k z i ≠ 0

def totalActive (k : ℕ) (z : Photo a K m l) := number (active k) z

def population (k : ℕ) (b : Bool) (z : Photo a K m l) :=
  if b then totalActive k (exchangePhoto z) else totalActive k z

def room (k : ℕ) : ℝ := 32*(2^(k+1):ℝ)^4 * (↑(2*(2*2^(k+1))+1:ℕ):ℝ)^2

variable (z : Photo a K m l)

theorem active_nn (k : ℕ) : 0 ≤ totalActive k z :=
  sum_nonneg fun _ _ => Mass.bit_nn _

theorem individual (k : ℕ) (b : Bool) (i : Sites m l) :
    |response k b z i| ≤ 32*(2^(k+1):ℝ)^4 *
      ∑ x ∈ disc (2*2^(k+1)), Mass.bit (active k (i+project m l x) z) := by
  by_cases hu : response k b z i = 0
  · rw [hu,abs_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => Mass.bit_nn _)
  obtain ⟨j,⟨x,hx,he⟩,hh⟩ := response_support z i hu
  refine (response_bound z i k b).trans (le_mul_of_one_le_right (by positivity) ?_)
  have ht : active k (i+project m l x) z := he ▸ hh
  rw [← Mass.bit_yes ht]
  exact single_le_sum (f:=fun x => Mass.bit (active k (i+project m l x) z))
    (fun _ _ => Mass.bit_nn _) (in_disc.mpr hx)

theorem all_response (k : ℕ) (b : Bool) :
    ∑ i, |response k b z i| ≤ room k * totalActive k z := by
  refine (sum_le_sum fun i _ => individual z k b i).trans ?_
  rw [← mul_sum,sum_comm]
  have he (x) : ∑ i, Mass.bit (active k (i+project m l x) z) = totalActive k z :=
    Equiv.sum_comp (Equiv.addRight (project m l x)) (fun i => Mass.bit (active k i z))
  simp only [he,sum_const,nsmul_eq_mul,disc_size,Nat.cast_pow,room,mul_assoc]
  exact le_rfl

theorem all_horizontal (k : ℕ) (b : Bool) :
    ∑ i, |horizontal k b z i| ≤ room k * population k b z := by
  cases b
  · exact all_response _ _ false
  refine le_trans (le_of_eq ?_) (all_response (exchangePhoto z) k true)
  exact Equiv.sum_comp (Equiv.prodComm _ _) (fun i => |response k true (exchangePhoto z) i|)


end Vortex

end Sheet
end Half
