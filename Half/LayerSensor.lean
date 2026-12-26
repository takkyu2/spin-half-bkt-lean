module

public import Half.LaneFrame
public import Half.Reframe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Local transfer tests for the full integer correction at one scale. -/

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


open Scene (reach)

abbrev halfSpan (k : ℕ) := 2^(4*k+11)
abbrev span (k : ℕ) := 2*halfSpan k

theorem wide (k : ℕ) : reach (k+1) < halfSpan k := by
  rw [halfSpan,pow_add,reach,pow_succ 2 k,mul_pow,← pow_mul,Nat.mul_comm 4 k]
  have ht : 0 < (2:ℕ)^(k*4) := by positivity
  omega

theorem wide' (k : ℕ) : reach (k+1) < span k / 2 := by
  rw [span,Nat.mul_div_cancel_left _ (by decide)]
  exact wide _

def lens (a K k : ℕ) [NeZero a] (b : Bool) : Sensor a (span k) (Label K) where
  left := left K
  top := top K
  commute := along_commute (fun _ => rfl)
  read y z := Scene.sample k b (frame z (centerAt (span k) y))
  skew := by
    intro l _ y z
    exact Scene.sample_mirror (mid_symmetry z (w:=halfSpan k) rfl y) _ _
  even := by
    intro l _ y z
    exact Scene.sample_up (height_symmetry z y) _ _
  slide := by
    intro l _ i y z
    exact (slide_frame z i y).sample_eq _
  trim := by
    intro l q j _ _ _ h i y z hy
    have hu : reach (k+1) < span k / 2 := wide' k
    exact (rows_frame z h i y ⟨by have := hy.1; omega,by have := hy.2; omega⟩).sample_eq _

theorem lens_segment (z : Photo a K m l) (h : m = span k*v) (i : ZMod v) (y : ZMod l)
    (b : Bool) :
    (lens a K k b).read y (readSegments _ h z i) = horizontal k b z (hub h i y) := by
  have he := (segment_frame z h i y (wide' k)).sample_eq b
  rw [sample_frame z,projected] at he
  exact he

theorem lens_part [NeZero j] (z : Photo a K m l) (h : m = span k*(2*j)) (i : ZMod (2*j))
    (y : ZMod l) (b : Bool) :
    |(lens a K k b).read y (part h (left K) i z)| = |horizontal k b z (hub h i y)| := by
  rw [← lens_segment]
  let A := lens a K k b
  have he (s : Photo a K (span k) l) : A.read y ((mirror (left K)).symm s) = -A.read y s := by
    have ht := A.skew y ((mirror A.left).symm s)
    rw [Equiv.apply_symm_apply] at ht
    exact neg_eq_iff_eq_neg.mp ht.symm
  unfold part
  split
  · rfl
  rw [he,abs_neg]


end Vortex

end Sheet
end Half
