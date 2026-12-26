module

public import Half.LongWave
public import QXY.AngleLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Static response to a real vector potential in the spin basis. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Real

variable {b : ℝ}

set_option exponentiation.threshold 8000

variable {n : ℕ}

open Spec

theorem peierls_eq (b : ℝ) (f : Bond n → ℝ) (t : ℝ) :
    peierls b f t = network 0 (b/2) (gridNet n n) (tag (t • f)) := by
  rw [peierls,network,install]
  congr 1
  exact sum_congr rfl fun a _ => by rw [edgeOp_square]; rfl

theorem probe_eq (b : ℝ) (f : Bond n → ℝ) (t : ℝ) :
    probeZ b f t = netZ 0 (b/2) (gridNet n n) (tag (t • f)) := by
  rw [probeZ,peierls_eq]; rfl

theorem probe_pos (b : ℝ) (f : Bond n → ℝ) (t : ℝ) : 0 < probeZ b f t := by
  rw [probe_eq]
  exact netZ_pos _ _ (grid_noloop n n) (tag_paired _)

theorem probe_curve (b : ℝ) (f : Bond n → ℝ) :
    HasDerivAt (fun t => log (probeZ b f t)) 0 0 ∧
    HasDerivAt (deriv fun t => log (probeZ b f t)) (-Clock.response (b/2) f) 0 := by
  obtain ⟨h₀,g,hg,ht,ha⟩ := Clock.curve (b/2) f
  let z := freeZ 0 (b/2) n n
  have hz : 0 < z := freeZ_pos ..
  have he : probeZ b f = fun t => z*(1-Clock.loss (b/2) f t) := by
    funext t
    rw [Clock.loss,probe_eq,sub_sub_cancel]
    exact (mul_div_cancel₀ _ hz.ne').symm
  have h (t : ℝ) : HasDerivAt (probeZ b f) (z*(-g t)) t := by
    rw [he]
    exact ((ht t).const_sub 1).const_mul z
  have hd (t : ℝ) := (h t).log (probe_pos b f t).ne'
  have hh : deriv (fun t => log (probeZ b f t)) = fun t => z*(-g t) / probeZ b f t :=
    funext fun t => (hd t).deriv
  refine ⟨by simpa only [hg,neg_zero,mul_zero,zero_div] using hd 0,?_⟩
  rw [hh]
  have hp : probeZ b f 0 = z := by simp only [he,h₀,sub_zero,mul_one]
  convert ((ha.neg.const_mul z).div (h 0) (probe_pos b f 0).ne') using 1
  rw [hg,hp]
  field_simp
  ring

theorem curvature_eq (b : ℝ) (f : Bond n → ℝ) : curvature b f = Clock.response (b/2) f := by
  rw [curvature,(probe_curve b f).2.deriv,neg_neg]

theorem F_eq (b : ℝ) : F b = Clock.F b := by
  funext n q
  rw [F,curvature_eq,curvature_eq]; rfl

theorem planeF_eq (b : ℝ) : planeF b = Clock.planeF b := by
  funext q
  rw [planeF,F_eq]; rfl

theorem transverseLimit_eq (hb : 0 < b) : transverseLimit b = Clock.tr b := by
  rw [transverseLimit,planeF_eq]
  exact (Clock.ordered_limit hb).limUnder_eq

end Half
