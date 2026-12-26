module

public import Half.Pauli
public import QXY.PairLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Column factorization of an arbitrary equal-time word and the reflected word. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

variable {n p r k : ℕ} {w v : Pattern} {c : ℝ}

def lane (p i : ℕ) : Pattern → Mat (Column 0 p) ℂ
  | [] => 1
  | z::u => (if i = z.1 then px (z.2:Coord p) else 1) * lane p i u

theorem lane_empty (p : ℕ) (hw : Fits r w) {i : ℕ} (hi : r ≤ i) : lane p i w = 1 := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have hz := hw z (by simp)
    rw [lane,ite_eq_right (by omega),one_mul]
    exact ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))

theorem lane_mirror (p i : ℕ) (w : Pattern) :
    Mirror (reflectSpin 0 (Coord p)) (lane p i w) (lane p i w) := by
  induction w with
  | nil => exact .one _
  | cons z w ih =>
    rw [lane]
    split
    · exact (px_mirror _).mul ih
    exact (Mirror.one _).mul ih

def reflectOp (n p : ℕ) :=
  renameMat (K := ℂ) (renameSites (Digit 0) (axisFold n p).reflection)

theorem lane_group (hw : Fits (side n) w) (p : ℕ) :
    renameMat (regroup 0 n p) (mat n p w) = tensor (fun x : Coord n => lane p x.val w) := by
  induction w with
  | nil => simp [mat,xword,lane,tensor_one]
  | cons z w ih =>
    have hz := hw z (by simp)
    have h := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    change renameMat (regroup 0 n p) (px ((z.1:Coord n),(z.2:Coord p)) * mat n p w) = _
    rw [map_mul,h,px,map_add,group_spin,group_spin,← map_add]
    change tensor (here (z.1:Coord n) (px (z.2:Coord p))) * _ = _
    rw [tensor_mul]
    congr 1
    funext x
    simp only [lane,here,← (ZMod.val_injective (side n)).eq_iff,ZMod.val_natCast_of_lt hz]

theorem lane_reflect (hw : Fits (side n) w) (p : ℕ) :
    renameMat (regroup 0 n p) (reflectOp n p (mat n p w)) =
      tensor (fun x : Coord n => lane p (flipX x).val w) := by
  induction w with
  | nil => simp [mat,xword,lane,tensor_one]
  | cons z w ih =>
    have hz := hw z (by simp)
    have h := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    let a := ((z.1:Coord n),(z.2:Coord p))
    have he : reflectOp n p (px a) = px (flipX a.1,a.2) := by
      rw [reflectOp,px,map_add,siteSpin,siteSpin,rename_slot,rename_slot]
      rfl
    change renameMat (regroup 0 n p) (reflectOp n p (px a * mat n p w)) = _
    rw [map_mul,he,map_mul,h,px,map_add,group_spin,group_spin,← map_add]
    change tensor (here (flipX (z.1:Coord n)) (px (z.2:Coord p))) * _ = _
    rw [tensor_mul]
    congr 1
    funext x
    have ht : x = flipX (z.1:Coord n) ↔ (flipX x).val = z.1 := by
      rw [show z.1 = (z.1:Coord n).val from (ZMod.val_natCast_of_lt hz).symm]
      simp only [ZMod.natCast_zmod_val,(ZMod.val_injective (side n)).eq_iff]
      exact ⟨fun h => by rw [h,flip_twice],fun h => by rw [← h,flip_twice]⟩
    simp only [lane,here,ht]

theorem clock_word (hc : 0 ≤ c) (A : SpinMat 0 (Rect n p))
    (B : Coord n → Mat (Column 0 p) ℂ) (h : renameMat (regroup 0 n p) A = tensor B) :
    Tendsto (fun k => (cycleProd (fun i => columnMat k c 0 (B i))).trace.re) atTop
      (𝓝 (obs c (gridNet n p) A)) := by
  change Tendsto _ atTop (𝓝 (exp (boxGen 0 c n p) * A).trace.re)
  rw [boxGen_zero,← rename_trace (regroup 0 n p),map_mul,rename_exp,grouped_eq,h]
  have ht := (traceLinearMap (Coord n → Column 0 p) ℂ ℂ).continuous_of_finiteDimensional
    |>.continuousAt.tendsto.comp ((clockStep_limit 0 c n p 0 0).mul_const (tensor B))
  refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr' (Eventually.of_forall fun k => ?_)
  change (clockStep 0 c n p 0 0 k * tensor B).trace.re = _
  have he (x : Coord n) (M : Mat (Record p k) ℂ) : seamColumn 0 x M = M := by
    ext s t; simp [seamColumn,vAngles,phase]
  rw [clock_contract hc]
  simp only [he]

end Half
