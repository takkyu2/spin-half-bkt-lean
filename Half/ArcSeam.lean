module

public import Half.ArcPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A crossing at angle t inserts two real directions at the half angle. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


open Complex
variable {f : Fold X} {x : X}

def direction (t : ℝ) : Vec := fun i => if i then Real.sin (t/2) else Real.cos (t/2)
def poles : Set (ℝ → Vec) := {fun _ => basis false, direction}

theorem pole : (fun _ => basis false) ∈ poles := by simp [poles]

def seam (x y : X) (t : ℝ) :=
  Complex.exp (t * I) • (siteSpin 0 x false * siteSpin 0 y true) +
  Complex.exp (-(t * I)) • (siteSpin 0 x true * siteSpin 0 y false)

theorem seam_zero (x y : X) : seam x y 0 = bond x y := by simp [seam,bond,add_comm]

theorem phase (t : ℝ) :
    direction t false + direction t true * I = Complex.exp ((t:ℂ)/2 * I) ∧
    direction t false - direction t true * I = Complex.exp (-((t:ℂ)/2 * I)) := by
  rw [← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  simp [direction,Complex.ofReal_sin,Complex.ofReal_cos,sub_eq_add_neg]

theorem cross_formula (hx : f.inside x) (t : ℝ) :
    1 + seam x (f.r x) t =
      (1/2:ℂ) • (leg f x false (direction t) * leg f x true (direction t) +
        leg f x true (direction t) * leg f x false (direction t)) := by
  let a := Complex.exp ((t:ℂ)/2 * I)
  let b := Complex.exp (-((t:ℂ)/2 * I))
  have h₀ : leg f x false (direction t) = a • siteSpin 0 x false +
      b • siteSpin 0 (f.r x) false := by
    dsimp [leg,Fold.total,Fold.delta,chirality,a,b]
    rw [← (phase t).1,← (phase t).2]
    module
  have h₁ : leg f x true (direction t) = b • siteSpin 0 x true +
      a • siteSpin 0 (f.r x) true := by
    dsimp [leg,Fold.total,Fold.delta,chirality,a,b]
    rw [← (phase t).1,← (phase t).2]
    module
  have ha : a*a = Complex.exp ((t:ℂ)*I) := by
    unfold a; rw [← Complex.exp_add]; congr 1; ring
  have hb : b*b = Complex.exp (-((t:ℂ)*I)) := by
    unfold b; rw [← Complex.exp_add]; congr 1; ring
  have hab : a*b = 1 := by simp [a,b,← Complex.exp_add]
  rw [h₀,h₁,seam]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ha,hb,hab,
    show b*a = 1 from (mul_comm ..).trans hab,one_smul,commuteSpin (f.off hx).symm]
  linear_combination (norm := module) -(1/2:ℂ) • slot_car x - (1/2:ℂ) • slot_car (f.r x)

theorem seam_acts (hx : f.inside x) :
    Acts f poles (fun t => 1 + seam x (f.r x) t) := by
  have h (b) : Acts f poles (fun t => leg f x b (direction t)) :=
    act (pure_leg hx (by simp [poles]) _)
  simp only [cross_formula hx]
  exact (((h false).mul (h true)).add ((h true).mul (h false))).smul
    ⟨1/2,by norm_num,by norm_num⟩

end Arcs
end Half
