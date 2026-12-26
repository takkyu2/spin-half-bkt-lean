module

public import Half.WindowRoom
public import Half.Tame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Finite-volume exponential tests for angular and correction edges in either direction. -/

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


theorem horizontal_price (hr : Ready ρ a) (A : Sensor a w (Label K)) (hw : Dyad w)
    (h : w = 2*v) (hm : Dyad m) (he : w*2*2 ≤ m)
    (H : Photo a K m l → Sites m l → ℝ)
    (hH : ∀ z i, A.eval false (dial K) z i = H z (cursor m l w i))
    (hc : ∀ u : ZMod l → ℝ, Capped u B →
      expense hr (A.total ((↑(w*2:ℕ):ℝ) • u)) (D*power ((↑(w*2:ℕ):ℝ) • u))) :
    Tame (prob hr m l (Label K)) H B (shape ρ m l) (↑(w*2:ℕ)*D) := by
  have hh : Tame (prob hr m l (Label K)) (A.eval false (dial K)) B
      (leak ρ (dim a l) a m) (↑(w*2:ℕ)*D) := by
    obtain ⟨i,hi⟩ := copies hm (hw.mul .two) he
    intro u hu
    exact A.finite hr (dim_side hr.ge l).ge false (dial K) h (s:=w*2) rfl hi u
      (fun x => hc _ (fun y => hu (x,y)))
  exact (hh.reindex _ hH).relax (shape_leak hr _ _) le_rfl

theorem Sparse.profile (hs : Sparse hr K k) (hc : cold ρ a) (he : Large a k m l) (b : Bool) :
    Tame (prob hr m l (Label K)) (horizontal k b) (1/(tier k:ℝ)^60)
      (shape ρ m l) (1/(scale a k:ℝ)^90) := by
  have hw : span k*2 ≤ m := by have := he.width; omega
  exact (horizontal_price hr (lens a K k b) (span_dyad k) (v:=halfSpan k) rfl he.dm he.width
    (horizontal k b) (fun z i => eval_flat z i b hw)
    (fun _ hu => (hs.long hc b).all l he.dl he.wl _ (lid_le hu))).relax le_rfl (total_fee a k)

theorem Sparse.tame (hs : Sparse hr K k) (hc : cold ρ a) (he : Large a k m l) (b : Bool) :
    Tame (prob hr m l (Label K)) (response k b) (1/(tier k:ℝ)^60)
      (shape ρ m l) (1/(scale a k:ℝ)^90) := by
  cases b
  · exact hs.profile hc he false
  rw [shape_symm]
  apply Tame.flip (hs.profile hc he.swap true)
  intro z i; simp [horizontal,double_exchange]

omit [NeZero l] in
theorem angle_lid (hc : cold ρ a) {u : ZMod l → ℝ} (hu : Capped u (1/10^300)) :
    Sensor.Lid a ((↑(2*2:ℕ):ℝ) • u) (Sensor.headroom ρ) := by
  apply Sensor.Lid.of_cap (c:=4/10^300) _ (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt (div_nonneg hc.pos.le (by positivity))]; linarith [a_cost hc,hc.pos]
  intro y
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  push_cast; linarith [hu y]

theorem angle_profile (hr : Ready ρ a) (K : ℕ) (hc : cold ρ a) (he : Large a k m l) :
    Tame (prob hr m l (Label K)) (angleAt false) (1/10^300) (shape ρ m l) (1/10^300) := by
  have hm := he.ample
  have hl : Sensor.firstHeight a*2 ≤ l :=
    (Nat.mul_le_mul_right _ (first_le a k)).trans he.wl
  have ht := horizontal_price hr (meter a (Coins K)) Dyad.two (v:=1) rfl he.dm he.ample
    (angleAt false) (fun z i => by rw [eval_meter z false i (by omega),spiral_flat]; rfl)
    (B:=1/10^300) (D:=2*Sensor.coefficient ρ)
    (fun _ hu => (pressure hr hc).all l he.dl hl _ (angle_lid hc hu))
  refine ht.relax le_rfl ?_
  have hp := hc.pos
  rw [Sensor.coefficient]
  push_cast
  field_simp
  linarith [seed_large hc]

theorem angle_tame (hr : Ready ρ a) (K : ℕ) (hc : cold ρ a) (he : Large a k m l) (b : Bool) :
    Tame (prob hr m l (Label K)) (angleAt b) (1/10^300) (shape ρ m l) (1/10^300) := by
  cases b
  · exact angle_profile hr K hc he
  rw [shape_symm]
  exact Tame.flip (angle_profile hr K hc he.swap) angle_swap


end Vortex

end Sheet
end Half
