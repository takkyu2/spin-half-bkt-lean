module

public import Half.AlarmPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Density cost for the local terminal event at arbitrary physical height, including both transverse boundaries. -/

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


open Scene (reach)
variable {p : ℕ} [NeZero j] {y₀ : ZMod l}


theorem twin_expense (hs : Sparse hr K n) (dl : Dyad l) (hh : widthAt n ≤ l)
    (hy : Inside (reach n+1) l y₀) :
    expense hr (twin (top K) (siren ρ n y₀)) (2000*ρ+1) := by
  unfold expense
  rw [charge_iff hr _ (left K)]
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop l] with e he
  have hm := (width_dyad n).mul (Dyad.two.mul (Dyad.power e))
  have hm' : l*2 ≤ widthAt n * (2*2^e) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (width_dyad _).pos)
    have := Nat.lt_two_pow_self (n:=e)
    omega
  refine (alarm_word_cost hs hm dl (by unfold widthAt at hh; omega) (j:=2^e) rfl hy).weaken ?_
  rw [zero_add,mul_add,mul_one]
  apply add_le_add_left
  apply le_trans (shape_price hr.nn hm')
  rw [Nat.cast_mul (widthAt n),div_le_iff₀ (by have := dl.pos; positivity)]
  rw [show 2000*ρ*((widthAt n:ℝ)*↑(2*2^e:ℕ)) =
    (↑(2*2^e:ℕ):ℝ)*(2000*ρ)*widthAt n by ring]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show widthAt n ≤ l*2 by omega))
    (by have := hr.nn; positivity)

theorem alarm_expense (hs : Sparse hr K n) (g : a*l ≤ side p)
    (h : 2*(a*l) ≤ side p) (dl : Dyad l) (hh : widthAt n ≤ l)
    (hy : Inside (reach n+1) l y₀) :
    (kit hr g (widthAt n) (Label K)).costs (siren ρ n y₀) (2000*ρ+1) := by
  have hf : Function.Commute (left K).symm (top K).symm := along_commute (fun _ => rfl)
  refine border_price hr g h hf _ (twin_expense hs dl hh hy) ?_
  have ht : 8*ρ*widthAt n / l ≤ 8*ρ := by
    rw [div_le_iff₀ (by have := dl.pos; positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by have := hr.nn; positivity)
  linarith [hr.nn]


end Vortex

end Sheet
end Half
