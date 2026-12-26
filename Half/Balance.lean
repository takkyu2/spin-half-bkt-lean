module

public import Half.Beam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Centering by the exact one-strip phase, preserving the order of the clock limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Mix

namespace Spot

variable {q r : Spot} {l m d a s u : ℕ}


theorem glow (hc : 0 ≤ c) (hn : side n = 2*l) (hq : q.x + 1 < l) (hr : r.x + 1 < l) (p : ℕ) :
    Tendsto (fun k => (white p k c ^ l * (lit q r p k c l)ᴴ).trace.re) atTop
      (𝓝 (sense (q.mir l) (r.mir l) n p c * freeZ 0 c n p)) := by
  let W (k : ℕ) := mirror l (q.beam p k) + mirror l (r.beam p k)
  have he (k) : white p k c ^ l * (lit q r p k c l)ᴴ = line c (side n) (W k) := by
    rw [lit,line_back,hn,two_mul,← line_blank]
    symm
    apply line_split
    · intro i hi
      simp [W,mirror,hi]
    intro i hi
    simp only [W,Pi.add_apply,lights,mirror,show ¬l+i < l by omega,ite_false,
      show 2*l-1-(l+i)=l-1-i by omega]
    funext s t v
    simp [back,add_comm]
  simp_rw [he]
  unfold sense
  refine trace_limit hc fun k a => ?_
  simp only [W,score_add,linear_add,mirror_score q hn hq,mirror_score r hn hr]

def center (q r : Spot) (p k : ℕ) (c : ℝ) (l : ℕ) (t : ℝ) :=
  lit q r p k c l - (t:ℂ) • white p k c ^ l

theorem center_mean (hc : 0 ≤ c) (hn : side n = l+m)
    (hq : q.x < l) (hr : r.x < l) (p : ℕ) (t : ℝ) :
    Tendsto (fun k => (center q r p k c l t * white p k c ^ m).trace.re) atTop
      (𝓝 ((sense q r n p c - t) * freeZ 0 c n p)) := by
  have h := (steady hc hn hq hr p).sub ((clear_limit hc n p).const_mul t)
  rw [sub_mul]
  simp only [center,sub_mul,Matrix.smul_mul,← pow_add,← hn,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact h

def delta (q r : Spot) (n p l : ℕ) (c : ℝ) :=
  ch c (gridNet n p) (q.test n p + r.test n p +
    ((q.mir l).test n p + (r.mir l).test n p)) -
    sense q r n p c * sense (q.mir l) (r.mir l) n p c

theorem fluct (hc : 0 ≤ c) (hn : side n = 2*l) (hq : q.x + 1 < l) (hr : r.x + 1 < l) (p : ℕ) :
    Tendsto (fun k => hs (center q r p k c l (sense q r n p c))) atTop
      (𝓝 (delta q r n p l c * freeZ 0 c n p)) := by
  let t := sense q r n p c
  have hh := (shine hc hn hq hr p).sub ((glow hc hn hq hr p).const_mul t)
  have hs := (center_mean hc (by rw [hn,two_mul] : side n = l+l) (by omega : q.x < l)
    (by omega : r.x < l) p t).const_mul t
  simp only [t,sub_self,zero_mul,mul_zero] at hs
  have hz := hh.sub hs
  rw [sub_zero] at hz
  convert hz using 1
  · ext k
    simp only [hs_trace,center,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,conjTranspose_pow,blank_star,mul_sub,sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,t]
  rw [delta,sub_mul,mul_assoc]

end Spot


end Clock
end Half
