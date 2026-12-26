module

public import Half.LongLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Enough space for all translated tests on dyadic tori. -/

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


structure Large (a k m l : ℕ) : Prop where
  dm : Dyad m
  dl : Dyad l
  wm : anchor a k*2 ≤ m
  wl : anchor a k*2 ≤ l

omit [NeZero a] in
theorem anchor_mono (a : ℕ) (h : j ≤ k) : anchor a j ≤ anchor a k := by
  unfold anchor scale tier
  gcongr

theorem first_le (a k : ℕ) [NeZero a] : Sensor.firstHeight a ≤ anchor a k := by
  have h₁ : 2^114 ≤ tier k ^ 899 := by
    rw [tier,← pow_mul]
    gcongr; omega
  have ht : a ≤ scale a k := Nat.le_mul_of_pos_right _ (tier_pos k).le
  rw [anchor,pow_succ']
  exact Nat.mul_le_mul ht (h₁.trans (Nat.pow_le_pow_left (cover_scale _ _) _))

theorem scale_le_anchor (a k : ℕ) [NeZero a] : 2*span k ≤ anchor a k :=
  (span_le k).trans ((Nat.pow_le_pow_right (tier_pos k).le (by decide : 5 ≤ 10)).trans
    (mesh_anchor _ _))

omit [NeZero a] [NeZero m] [NeZero l] in
theorem Large.swap (h : Large a k m l) : Large a k l m := ⟨h.dl,h.dm,h.wl,h.wm⟩

omit [NeZero a] [NeZero m] [NeZero l] in
theorem Large.down (h : Large a k m l) (he : j ≤ k) : Large a j m l :=
  ⟨h.dm,h.dl,(Nat.mul_le_mul_right _ (anchor_mono a he)).trans h.wm,
    (Nat.mul_le_mul_right _ (anchor_mono a he)).trans h.wl⟩

omit [NeZero m] [NeZero v] in
theorem copies (hm : Dyad m) (hv : Dyad v) (he : v*2 ≤ m) :
    ∃ i : ℕ, m = v*(2*2^i) := by
  obtain ⟨i,h⟩ := (hv.mul Dyad.two).part hm he
  exact ⟨i,by rw [h,mul_assoc]⟩

omit [NeZero m] [NeZero l] in
theorem Large.ample (h : Large a k m l) : 8 ≤ m := by
  have ht := (gap_mesh k).trans_le (mesh_anchor a k)
  have hw := h.wm
  have hv : tier k ≤ gapSize k := le_self_pow₀ (tier_pos k).le (by decide)
  have hg := tier_large k
  omega

omit [NeZero m] [NeZero l] in
theorem Large.width (h : Large a k m l) : span k*2*2 ≤ m := by
  have := scale_le_anchor a k
  have := h.wm
  omega

theorem shape_leak (hr : Ready ρ a) (m l : ℕ) [NeZero m] [NeZero l] :
    leak ρ (dim a l) a m ≤ shape ρ m l := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have ha : 0 < (a:ℝ) := Nat.cast_pos.mpr (NeZero.pos a)
  have hp := hr.nn
  rw [leak,dim_side hr.ge l,Nat.cast_mul,Nat.cast_mul,shape]
  have he : 32*ρ*((a:ℝ)*l)/((a:ℝ)*m) = 32*ρ*((l:ℝ)/m) := by field_simp
  rw [he]
  linarith [show 0 ≤ ρ*((m:ℝ)/l) by positivity,show 0 ≤ ρ*((l:ℝ)/m) by positivity]


end Vortex

end Sheet
end Half
