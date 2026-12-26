module

public import Half.Doublet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quarter-turn interaction and its normalization in physical units. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


def axis (d a : Bool) := if d then !a else a
def phase (d a : Bool) := if d then sign a else (1:ℝ)

def twistedBond (y x : X) (d : Bool) :=
  ∑ a : Bool, s y a * (phase d a • s x (axis d a))

def angle (d : Bool) : ℝ := if d then Real.pi/2 else 0

theorem duo_x (x : X) : duo x false = siteSpin 0 x false + siteSpin 0 x true := by
  change atSlot x (ladderC 0 + (ladderC 0)ᵀ) = _
  rw [map_add]; rfl

theorem duo_y (x : X) :
    duo x true = Complex.I • (siteSpin 0 x true - siteSpin 0 x false) := by
  change atSlot x (Complex.I • ((ladderC 0)ᵀ - ladderC 0)) = _
  rw [map_smul,map_sub]; rfl

theorem pivot (y x : X) (d : Bool) :
    (2:ℂ) • Arcs.seam y x (angle d) =
    ∑ a : Bool, duo y a * ((phase d a:ℂ) • duo x (axis d a)) := by
  have ha : Complex.exp (-((Real.pi/2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [neg_mul,Complex.exp_neg,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I,Complex.inv_I]
  push_cast at ha
  cases d
  · simp only [angle,Bool.false_eq_true,ite_false,Arcs.seam_zero,bond,
      Fintype.sum_bool,axis,phase,Complex.ofReal_one,one_smul,duo_x,duo_y]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I]
    simp only [add_mul,mul_add,
      sub_mul,mul_sub]
    module
  simp only [angle,ite_true,Arcs.seam,← neg_mul,ha,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I,Fintype.sum_bool,axis,phase,sign,Bool.false_eq_true,
    ite_false,Bool.not_false,Bool.not_true,Complex.ofReal_neg,Complex.ofReal_one,
    duo_x,duo_y,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,sub_mul,mul_sub]
  module

theorem pivot_local (y x : X) (d : Bool) :
    renameMat (bits X) ((2:ℂ) • Arcs.seam y x (angle d)) =
      convertAxis X (complexify (twistedBond y x d)) := by
  rw [pivot]
  simp only [twistedBond,map_sum,map_mul,map_smul,oriented,complexify_smul]

def seamGen (n p : ℕ) (d : Bool) :=
  ∑ e : Edge n p, twistedBond (rectTip e) e.1 (d && seamX e)

theorem ordinary (n p : ℕ) : seamGen n p false = exchange (gridNet n p) := by
  apply sum_congr rfl
  intro e _
  rw [twistedBond,Fintype.sum_bool,add_comm]
  simp [base,gridNet,axis,phase,s_comm (rectTip e) e.1]

theorem seam_trace (r : ℝ) (n p : ℕ) (d : Bool) :
    (exp (r • seamGen n p d)).trace = boxZ 0 (2*r) n p (angle d) 0 := by
  have hg : network 0 (2*r) (gridNet n p) (tag (angles (angle d) 0)) =
      (r:ℂ) • ∑ e : Edge n p, (2:ℂ) • Arcs.seam (rectTip e) e.1 (angle (d && seamX e)) := by
    rw [network,install,Fintype.sum_prod_type,← Finset.smul_sum,smul_smul,
      Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm (r:ℂ)]
    congr 1
    apply sum_congr rfl
    intro e _
    cases d <;> simp [edgeOp,gridNet,tag,angles,spinPhase,cis,Arcs.seam,angle,add_comm]
  have he : renameMat (bits (Rect n p)) (network 0 (2*r) (gridNet n p) (tag (angles (angle d) 0))) =
      convertAxis _ (complexify (r • seamGen n p d)) := by
    rw [hg,map_smul,map_sum]
    simp only [pivot_local,seamGen,complexify_smul,map_sum]
    rw [map_smul,map_sum]
  change _ = (exp (network 0 (2*r) (gridNet n p) (tag (angles (angle d) 0)))).trace.re
  rw [rename_partition _ he,convertAxis,← into_exp,into_trace,← complexify_exp,
    complexify_trace,Complex.ofReal_re]

end Polar
end Half
