module

public import Half.Lane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Products representing a strip, and contraction of a strip with its mirror. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

variable {n p r k : ℕ} {w v : Pattern} {c : ℝ}

def path (p r k : ℕ) (c : ℝ) (w : Pattern) :=
  List.ofFn fun i : Fin r => columnMat k c 0 (lane p i.val w)

def kernel (p r k : ℕ) (c : ℝ) (w : Pattern) := (path p r k c w).prod

theorem adjoint_product {D : Type} [Fintype D] [DecidableEq D] (M : List (Mat D ℂ)) :
    (M.reverse.map fun A => Aᴴ).prod = M.prodᴴ := by
  induction M with
  | nil => simp
  | cons a w h => simp only [List.reverse_cons,List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,mul_one,conjTranspose_mul,h]

theorem path_plain (p k : ℕ) (c : ℝ) (hr : r ≤ side n) (hw : Fits r w) :
    cycleProd (fun x : Coord n => columnMat k c 0 (lane p x.val w)) =
    kernel p r k c w * TM 0 p k c 0 ^ (side n - r) := by
  rw [cycleProd,kernel,← List.prod_replicate,← List.prod_append]
  congr 1
  apply List.ext_getElem
  · simp only [path,List.length_append,List.length_ofFn,List.length_replicate]
    omega
  intro i h₁ h₂
  rw [List.getElem_ofFn,Function.comp_apply,zIndex_val,List.getElem_append]
  simp only [path,List.length_ofFn]
  split
  · rw [List.getElem_ofFn]
  · rename_i h
    rw [List.getElem_replicate,lane_empty p hw (by omega)]
    rfl

theorem path_mirror (p k : ℕ) (c : ℝ) (hr : side n = 2*r) (hw : Fits r w) (hv : Fits r v) :
    cycleProd (fun x : Coord n => columnMat k c 0 (lane p x.val w * lane p (flipX x).val v)) =
    kernel p r k c w * (kernel p r k c v)ᴴ := by
  rw [cycleProd,kernel,kernel,← adjoint_product,← List.prod_append]
  congr 1
  apply List.ext_getElem
  · simp only [path,List.length_append,List.length_ofFn,List.length_map,List.length_reverse]
    omega
  intro i h₁ h₂
  rw [List.getElem_ofFn,Function.comp_apply,flip_val,zIndex_val,List.getElem_append]
  simp only [path,List.length_ofFn]
  split
  · rename_i h
    rw [List.getElem_ofFn,lane_empty p hv (by omega),mul_one]
  rename_i h
  rw [lane_empty p hw (by omega),one_mul,List.getElem_map,List.getElem_reverse,
    List.getElem_ofFn,column_reflect (lane_mirror p _ v)]
  simp only [List.length_ofFn]
  rw [show side n - (i+1) = r-1-(i-r) by omega]

theorem kernel_limit (hc : 0 ≤ c) (hr : r ≤ side n) (hw : Fits r w) (p : ℕ) :
    Tendsto (fun k => (kernel p r k c w * TM 0 p k c 0 ^ (side n-r)).trace.re)
      atTop (𝓝 (obs c (gridNet n p) (mat n p w))) := by
  have h := clock_word hc _ _ (lane_group (w := w) (n := n) (fun z hz => (hw z hz).trans_le hr) p)
  simpa only [path_plain p _ _ hr hw] using h

theorem mirror_limit (hc : 0 ≤ c) (hr : side n = 2*r) (hw : Fits r w) (hv : Fits r v) (p : ℕ) :
    Tendsto (fun k => (kernel p r k c w * (kernel p r k c v)ᴴ).trace.re)
      atTop (𝓝 (obs c (gridNet n p) (mat n p w * reflectOp n p (mat n p v)))) := by
  have he : renameMat (regroup 0 n p) (mat n p w * reflectOp n p (mat n p v)) =
      tensor (fun x : Coord n => lane p x.val w * lane p (flipX x).val v) := by
    rw [map_mul,lane_group (fun z hz => (hw z hz).trans_le (by omega)),
      lane_reflect (fun z hz => (hv z hz).trans_le (by omega)),tensor_mul]
  simpa only [path_mirror p _ _ hr hw hv] using clock_word hc _ _ he

end Half
