module

public import Half.Flux
public import Half.Kinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Static curvature of an arbitrary real bond probe. No exchange of limits. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix.Norms.Operator

def loss (c : ℝ) (f : Edge n p → ℝ) (t : ℝ) :=
  1 - netZ 0 c (gridNet n p) (tag (t • f)) / freeZ 0 c n p

def response (c : ℝ) (f : Edge n p → ℝ) := deriv (deriv (loss c f)) 0

theorem smooth (c : ℝ) (f : Edge n p → ℝ) : ContDiff ℝ 2 (loss c f) := by
  let D := Spins 0 (Rect n p)
  let W (t : ℝ) := network 0 c (gridNet n p) (tag (t • f))
  have hw : ContDiff ℝ 2 W := by
    unfold W network install
    apply ContDiff.const_smul
    apply ContDiff.sum
    rintro ⟨e,b⟩ _
    refine ContDiff.smul (f := fun t : ℝ => tag (t • f) (e,b)) (g := fun _ => edgeOp 0 (gridNet n p) (e,b)) ?_ contDiff_const
    simp only [tag,spinPhase,cis,Pi.smul_apply,smul_eq_mul]
    apply ContDiff.cexp
    have hc (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
        ContDiff ℝ 2 (fun x => (g x : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const
    apply hc
    cases b <;> simp <;> fun_prop
  have he : ContDiff ℝ 2 (NormedSpace.exp : Mat D ℂ → Mat D ℂ) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt
  let T := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap D ℝ ℂ)
  exact contDiff_const.sub ((Complex.reCLM.contDiff.comp
    (T.contDiff.comp (he.comp hw))).div_const (freeZ 0 c n p))

theorem curve (c : ℝ) (f : Edge n p → ℝ) : Curvature (loss c f) (response c f) := by
  have h := smooth c f
  have hd (t : ℝ) := (h.differentiable (by norm_num) t).hasDerivAt
  refine ⟨?_,deriv (loss c f),?_,hd,(h.differentiable_deriv_two 0).hasDerivAt⟩
  · rw [loss,zero_smul,show tag (0 : Edge n p → ℝ) = neutral _ from tag_zero,
      ← freeZ_eq,div_self (freeZ_pos ..).ne',sub_self]
  have he (t : ℝ) : loss c f (-t) = loss c f t := by
    rw [loss,loss,neg_smul,tag_neg,netZ_conj]
  have hn := (hd (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have hu : HasDerivAt (loss c f) (-(deriv (loss c f) 0)) 0 := by
    simpa only [Function.comp_def,he,neg_zero,mul_neg,mul_one] using hn
  linarith only [hu.unique (hd 0)]

theorem parabola (A B : ℝ) : Curvature (fun t => A*t^2/2 + B*t^4) A := by
  refine ⟨by norm_num,fun t => A*t + 4*B*t^3,by norm_num,?_,?_⟩
  · intro t
    convert (((hasDerivAt_id' t).pow 2).const_mul A |>.div_const 2).add
      (((hasDerivAt_id' t).pow 4).const_mul B) using 1
    norm_num
    ring
  simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul A).add
    (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (4*B))

theorem bound (hc : 0 ≤ c) (f : Edge n p → ℝ) :
    response c f ≤ c * ∑ e, f e ^ 2 := by
  apply (curve c f).compare (parabola _ 0)
  intro t
  have hx := net_cost (grid_noloop n p) hc (t • f)
  rw [← freeZ_eq] at hx
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum] at hx
  let r := c / 2 * (t^2 * ∑ e, f e ^ 2)
  have hl : Real.exp (-r) ≤ netZ 0 c (gridNet n p) (tag (t • f)) / freeZ 0 c n p := by
    rw [le_div_iff₀ (freeZ_pos ..),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hx
  rw [loss]
  unfold r at *
  linarith only [hl,Real.add_one_le_exp (-(c/2 * (t^2 * ∑ e, f e ^ 2)))]

theorem full (hc : 0 ≤ c) (n : ℕ) (i : Bool) :
    response c (fun e : Edge n n => distributed 1 e) = U 0 n 1 c i := by
  have he : loss c (fun e : Edge n n => distributed 1 e) = angleLoss 0 n 1 c i := by
    funext t
    have ht : t • (fun e : Edge n n => distributed 1 e) = distributed t := by
      funext e
      simp only [distributed,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    rw [angleLoss,square_box,square_free,mul_one,loss,ht,← distribute]
  have h := curve c (fun e : Edge n n => distributed 1 e)
  rw [he] at h
  have hu := curvature_U (J := 1) (β := c) (by rwa [mul_one]) 0 n i
  exact le_antisymm (h.compare hu fun _ => le_rfl) (hu.compare h fun _ => le_rfl)

end Clock
end Half
