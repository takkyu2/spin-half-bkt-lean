module

public import Half.Kubo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The real-axis second derivative is the response times the unperturbed partition function. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {n k : ℕ} {b c q r : ℝ}

def along (c : ℝ) (f : Bond n → ℝ) (x : ℝ) :=
  gen 0 n (fun a => c * Real.exp (x * directed f a))

def realZ (c : ℝ) (f : Bond n → ℝ) (x : ℝ) := (exp (along c f x)).trace

theorem real_axis (c : ℝ) (f : Bond n → ℝ) (t : ℝ) :
    (pressure c f t).re = realZ c f t := by
  have he : complexify (along c f t) = potential c f t := by
    simp only [along,gen,potential,map_sum,complexify_smul,Complex.ofReal_mul,Complex.ofReal_exp]
  rw [pressure,← he,← complexify_exp,complexify_trace,Complex.ofReal_re,realZ]

theorem imaginary_axis (c : ℝ) (f : Bond n → ℝ) (t : ℝ) :
    (pressure c f (t*Complex.I)).re = netZ 0 c (gridNet n n) (tag (t • f)) := by
  have he : potential c f (t*Complex.I) = network 0 c (gridNet n n) (tag (t • f)) := by
    rw [potential,network,install,Finset.smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_smul,edgeOp_square]
    simp only [tag,spinPhase,cis,directed,Pi.smul_apply,smul_eq_mul]
    split <;> simp [mul_right_comm]
  rw [pressure,he]; rfl

theorem part_free (c : ℝ) (n : ℕ) :
    part 0 n c = freeZ 0 c n n := by
  have he := square_free 0 n 1 c
  rw [Z,heat_eq,mul_one] at he
  exact he

theorem constitutive (c : ℝ) (f : Bond n → ℝ) :
    Clock.response c f * part 0 n c = deriv (deriv (realZ c f)) 0 := by
  have hh := quarter (pressure c f) (entire c f)
  simp_rw [real_axis,imaginary_axis] at hh
  obtain ⟨_,g,_,ht,hg⟩ := Clock.curve c f
  let z := freeZ 0 c n n
  let p := fun t : ℝ => netZ 0 c (gridNet n n) (tag (t • f))
  have hz : 0 < z := freeZ_pos ..
  have he : p = fun t => z*(1-Clock.loss c f t) := by
    funext t
    rw [Clock.loss,sub_sub_cancel]
    exact (mul_div_cancel₀ _ hz.ne').symm
  have hd : deriv p = fun t => z*(-g t) := by
    rw [he]
    exact funext fun t => (((ht t).const_sub 1).const_mul z).deriv
  change deriv (deriv p) 0 = -deriv (deriv (realZ c f)) 0 at hh
  have hh' : HasDerivAt (fun t => z*(-g t)) (z*(-Clock.response c f)) 0 := hg.neg.const_mul z
  rw [hd,hh'.deriv,mul_neg,neg_inj] at hh
  rw [part_free,mul_comm]
  exact hh

def velocity (c : ℝ) (f : Bond n → ℝ) (x : ℝ) :=
  gen 0 n (fun a => c * Real.exp (x * directed f a) * directed f a)

def contact (c : ℝ) (f : Bond n → ℝ) := gen 0 n (fun a => c * directed f a ^ 2)

theorem along_deriv (c : ℝ) (f : Bond n → ℝ) (x : ℝ) :
    HasDerivAt (along c f) (velocity c f x) x := by
  unfold along velocity gen
  apply HasDerivAt.fun_sum
  intro a _
  simpa only [one_mul,mul_assoc] using!
    (((((hasDerivAt_id' x).mul_const (directed f a)).exp).const_mul c).smul_const (hop 0 a))

theorem velocity_deriv (c : ℝ) (f : Bond n → ℝ) :
    HasDerivAt (velocity c f) (contact c f) 0 := by
  unfold velocity contact gen
  apply HasDerivAt.fun_sum
  intro a _
  simpa only [zero_mul,Real.exp_zero,one_mul,mul_assoc,sq] using!
    ((((((hasDerivAt_id' (0:ℝ)).mul_const (directed f a)).exp).const_mul c).mul_const
      (directed f a)).smul_const (hop 0 a))

end Kubo
end Half
