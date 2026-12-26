module

public import Half.Population
public import Half.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Very small constant pressure for a single unscaled trial profile. -/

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


open Sensor (Lid)

theorem Sparse.standby (hs : Sparse hr K k) (hc : cold ρ a)
    (b : Bool) (hl : l = anchor a k*2) (u : ZMod l → ℝ)
    (hu : Lid (span k) u (2*cap k)) :
    expense hr ((lens a K k b).total u) (allowance a k ^ 3) := by
  have hd : Dyad l := hl.symm ▸ (anchor_dyad (Dyad.sized hc.2) k).mul Dyad.two
  have ht : mesh k ≤ l := by have := mesh_anchor a k; omega
  unfold expense
  rw [charge_iff hr _ (left K)]
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop l] with i hi
  have hm := (span_dyad k).mul (Dyad.two.mul (Dyad.power i))
  have hm' : l ≤ span k * (2*2^i) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (span_dyad _).pos)
    have := Nat.lt_two_pow_self (n:=i)
    omega
  rw [zero_add]
  exact (hs.population_price b hm hd (ht.trans hm') ht (j:=2^i) rfl u (interior_lid hu)
    (layer_fee _)).weaken (reserve hc rfl hl hm')


end Vortex

end Sheet
end Half
