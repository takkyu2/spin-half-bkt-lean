module

public import Half.AngularBudget
public import Half.LayerBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Room for the uniform word estimate and a summable boundary cost on the complementary layers. -/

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

omit [NeZero l] [NeZero m] [NeZero a] in
theorem scale_room (h : k ≤ n) : (scale a k:ℝ)^900 ≤ m := by
  apply le_trans _ H.wide
  exact_mod_cast anchor_mono a h

omit [NeZero l] [NeZero m] in
theorem roomy (hc : cold ρ a) : 10^6*ρ ≤ m := by
  refine le_trans (mul_le_mul (scale_large a n) (scale_temp hc n) hc.pos.le
    (scale_pos a n).le) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ (scale_one a n).le (show 2+1 ≤ 900 by decide)).trans H.wide

omit [NeZero l] [NeZero m] in
theorem rental (hr : Ready ρ a) (hc : cold ρ a) [NeZero j] (he : m = 4*(4*j)) :
    rent ρ (dim a (1*(2*j))) p ≤ j/4 := by
  have hs := H.short
  rw [he,show 2*(a*(4*(4*j))) = 16*(a*(1*(2*j))) by ring] at hs
  refine (rent_le hr.nn _ _).trans ?_
  apply le_trans (b:=128*ρ)
  · rw [div_le_iff₀ (side_pos _),dim_side hr.ge]
    have hh : (side p:ℝ) ≤ 16*↑(a*(1*(2*j)):ℕ) := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_left hh hr.nn]
  have hu := H.roomy hc
  rw [he] at hu; push_cast at hu
  linarith [hr.nn]

theorem correction (hr : Ready ρ a) (hc : cold ρ a) (hK : 2^n ≤ K) (hk : k < n)
    (hq : |q| = thrust ρ m) :
    (law hr H.fits m true (Label K)).Cost
      (fun z => scale a k * (-4*applyLine (layerOn k) q z)) (1+leak ρ p a m) := by
  have hh : Sparse hr K k := sparse hr hc (K:=K) ((Nat.pow_le_pow_right (by decide) hk.le).trans hK)
  obtain ⟨hu,hv⟩ := layer_budget hc (H.scale_room hk.le) H.slim (hq.le.trans (thrust_le hr.nn))
  refine (H.layer_price hc hh hk.le hu).mono (fun z => ?_) ?_
  · rw [applyLine_mul,applyLine_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (line_power _) (by positivity)).trans hv) le_rfl

end Stage


end Vortex

end Sheet
end Half
