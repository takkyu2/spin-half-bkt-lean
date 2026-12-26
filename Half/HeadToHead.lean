module

public import Half.CutTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lag representation of the longitudinal covariance, with a reflection in the cut locations. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


def cross (c : ℝ) (k : ℕ) (x y : Coord p) (i j : ℕ) :=
  (probe k x * bare p k c ^ i * probe k y * bare p k c ^ j).trace

theorem trace_id (hc : 0 ≤ c) (hn : side n = i+j) (hi : 0 < i) (hj : 0 < j)
    (x y : Coord p) (k : ℕ) :
    cross c k x y i j = moment c n k x y i * freeZ 0 c n p := by
  rw [moment,avg_def,div_mul_cancel₀ _ (freeZ_pos ..).ne']
  let W (w : List (Ribbon p k)) := current x w * current y (w.drop i)
  have he : (sumPaths (side n) c W).trace =
      total c n p k (fun w => curr w 0 x * curr w i y) := by
    rw [trace_pin hc]
    congr 1
    funext w
    have hx := read x w (show 0 < side n by omega)
    rw [List.drop_zero,Nat.cast_zero] at hx
    unfold W
    rw [hx,read _ _ (by omega)]
  rw [← he,hn]
  have hh : sumPaths (i+j) c W =
      sumPaths i c (current x) * sumPaths j c (current y) := by
    refine glue c fun u v hu _ => ?_
    have hd : (u++v).drop i = v := by rw [← hu,List.drop_left]
    simp only [W,hd,current,List.getElem?_append_left (by omega : 0 < u.length)]
  rw [hh,cross,show i = 1+(i-1) by omega,show j = 1+(j-1) by omega,first,first,
    pow_add (bare p k c) 1,pow_add (bare p k c) 1,pow_one]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (bare p k c)]
  simp only [Matrix.mul_assoc,← pow_succ]
  rw [← Matrix.mul_assoc (bare p k c) (bare p k c ^ (i-1)),(Commute.self_pow ..).eq,
    Matrix.mul_assoc _ (bare p k c),pow_succ' (bare p k c) (j-1)]

theorem symmetry (c : ℝ) (k : ℕ) (x y : Coord p) (i j : ℕ) :
    cross c k x y i j = cross c k x y j i := by
  rw [cross,cross,← trace_transpose]
  simp only [transpose_mul,transpose_pow,(bare_symm ..).eq,probe,diagonal_transpose]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ (diagonal _)]
  simp only [Matrix.mul_assoc]

def norm (c : ℝ) (p k i j : ℕ) := energy (bare p k c) (probe k (0:Coord p)) i j

theorem norm_eq (hc : 0 ≤ c) (x : Coord p) (k : ℕ) (hi : 0 < i) (hj : 0 < j) :
    energy (bare p k c) (probe k x) i j = norm c p k i j := by
  let n := 2*i+2*j-4
  have hn : side n = 2*i+2*j := by unfold side n; omega
  have he (y : Coord p) : energy (bare p k c) (probe k y) i j =
      moment c n k 0 (0:Coord p) (2*i:ℕ) * freeZ 0 c n p := by
    rw [energy_eq (bare_symm ..),show (probe k y)ᵀ = probe k y from diagonal_transpose _]
    have h := trace_id hc hn (by omega) (by omega) y y k
    rw [moment,at_origin,sub_self,sub_zero] at h
    exact h
  rw [norm,he,he]

theorem norm_cross (c : ℝ) (p k i j : ℕ) :
    norm c p k i j = cross c k (0:Coord p) 0 (2*i) (2*j) := by
  rw [norm,energy_eq (bare_symm ..),probe,diagonal_transpose]
  rfl

end Cut


end Clock
end Half
