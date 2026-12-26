module

public import Half.StagePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniform stripe estimate in the twisted mass. The finite angular cost includes the constant from the odd uniform word. -/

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
variable {p : ℕ} {q : ℝ}


variable {M : ℕ}


namespace Stage

variable (H : Stage ρ a n m l p)
include H

theorem angular_expense (hr : Ready ρ a) (hc : cold ρ a) (K : ℕ)
    (hq : |q| = thrust ρ m) :
    (kit hr H.fits 2 (Label K)).costs ((meter a (Coins K)).total
      ((4/ampX ρ m) • stripe (2*q))) 2 := by
  let u := ((4/ampX ρ m) • (stripe (2*q) : ZMod l → ℝ))
  have he : power u ≤ ρ/10^155 := stripe_budget hc.pos H.slim hq
  have hv : Sensor.Lid a u (Sensor.headroom ρ) :=
    Sensor.Lid.of_power (by have := H.block; omega) (Real.sqrt_nonneg _)
      (by rw [Sensor.headroom_sq hr.nn]; exact he)
  have hh : Sensor.firstHeight a ≤ l := (first_le _ n).trans (by have := H.abundant; omega)
  have ht : Sensor.Clean a u := fun i hi => by
    unfold u; rw [Pi.smul_apply,stripe_clean _ H.block _ hi,smul_zero]
  refine Form.Kit.costs.mono ((pressure (X:=Coins K) hr hc).edge H.fits H.dl hh H.remote u ht hv) ?_
  unfold Sensor.coefficient
  have hp := hc.pos
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem angular (hr : Ready ρ a) (hc : cold ρ a) (K : ℕ) (hq : |q| = thrust ρ m) :
    (law hr H.fits m true (Label K)).Cost
      (fun z => 2 * applyLine rawLink q z) (2*ρ/10^174) := by
  obtain ⟨j,hj,he⟩ := H.blocks
  let : NeZero j := ⟨hj.ne'⟩
  have hm : 4 ≤ m := by have := H.many; have := H.slim; omega
  have hx := ampX_le (ρ:=ρ) (m:=m) (by linarith [H.roomy hc,hr.nn])
  let A := meter a (Coins K)
  have hu := H.angular_expense hr hc K hq
  have hu' : (kit hr H.fits 2 (Label K)).costs
      (A.total ((↑(4:ℕ)/ampX ρ m) • stripe (2*q))) 2 := by norm_cast
  have ht := A.uniform hr H.fits true (dial K) (q:=1) rfl (s:=4) rfl he
    (stripe (2*q)) (ampX_pos hc.pos m) hx (H.rental hr hc he) hu'
  have hw := score_line (m:=m) (l:=l) A rawLink (2*q) (fun z i => eval_meter z true i hm)
  refine ht.mono (fun z => le_of_eq ?_) ?_
  · rw [← applyLine_mul,← hw]; rfl
  rw [ampX_sq hr.nn]
  have hd : ((4*j:ℕ):ℝ) ≤ m := by exact_mod_cast (show 4*j ≤ m by omega)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hd (by have := hr.nn; positivity)) le_rfl) ?_
  have hs : (m:ℝ)*(10^11*(ρ/(10^185*m))) = ρ/10^174 := by
    have hp := NeZero.pos m; field_simp
  rw [hs]
  linarith only [seed_large hc]

end Stage


end Vortex

end Sheet
end Half
