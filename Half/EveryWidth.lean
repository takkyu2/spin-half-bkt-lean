module

public import Half.FindStage
public import Half.RatioChange
public import Half.ArcScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Pass the twist work estimate to every sufficiently large even physical width at fixed inverse temperature. -/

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


variable {X P' N : ℕ}

open Real Arcs

omit [NeZero l] in
theorem Stage.extend (H : Stage ρ a n m l p) (hr : Ready ρ a) (hc : cold ρ a)
    (hw : a*m ≤ side N) (hs : 2*n*(side N-a*m) ≤ a*m) (he : Even (side N))
    (hx : 2*exp (32*ρ) ≤ n*exp (-(ρ/10^174))) :
    ρ/10^175 ≤ work (2*ρ) N p := by
  let : NeZero l := ⟨H.dl.pos.ne'⟩
  have ht : 0 < (n:ℝ) := hc.pos.trans_le H.late
  obtain ⟨t,ht',hd⟩ := H.half_width
  have hp := H.short
  have hu : side (dim a m) = 2*side t := (dim_side hr.ge m).trans ht'
  rw [mul_assoc] at hs
  have hv := Trim.ratio_change hr.nn hd he hu (d:=side N-a*m) (by omega)
    (by omega : n*(side N-a*m) ≤ side t) (p:=p) (by omega) (Nat.cast_pos.mp ht) hx
    (exp_le_one_iff.mpr (by linarith only [hc.pos])) (H.aligned_ratio hr hc)
  rw [← neg_le_neg_iff,← exp_le_exp,work_ratio]
  exact hv.trans (exp_slack (by linarith only [seed_large hc]))

omit [NeZero a] in
theorem cutoff_level (ρ : ℝ) :
    ∃ k : ℕ, ρ ≤ k ∧ 2*exp (32*ρ) ≤ k*exp (-(ρ/10^174)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max ρ (2*exp (32*ρ) / exp (-(ρ/10^174))))
  rw [max_lt_iff,div_lt_iff₀ (exp_pos _)] at hk
  exact ⟨k,hk.1.le,hk.2.le⟩

theorem wide_boxes (hρ : 2^3500 ≤ ρ) :
    ∃ R : ℕ, ∀ N p : ℕ, R ≤ side N → Even (side N) → side p ≤ side N →
      side N ≤ 2*side p → ρ/10^175 ≤ work (2*ρ) N p := by
  obtain ⟨a,ha⟩ := Polar.sized hρ
  have hr := ready hρ ha
  have hc : cold ρ a := ⟨hρ,ha⟩
  let : NeZero a := ⟨by have := hr.ge; omega⟩
  obtain ⟨k,hk,hx⟩ := cutoff_level ρ
  refine ⟨threshold a k,?_⟩
  intro N p hN he hp hp'
  obtain ⟨n,hn,hl,hu⟩ := choose_level hN
  have hh : (k:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m,l,hm,H,hw,hs⟩ := find_stage hc hl hu (hk.trans hh) hp hp'
  let : NeZero m := ⟨hm.ne'⟩
  exact H.extend hr hc hw hs he (hx.trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le))


end Vortex

end Sheet
end Half
