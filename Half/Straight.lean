module

public import Half.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Signed sums along one coordinate, and the discrete endpoint identity. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


def offset (u : Bool) (i : ℕ) : ℤ := if u then -((i:ℤ)+1) else i

def dirSign (u : Bool) : ℤ := if u then 1 else -1

def line (b u : Bool) (n : ℕ) (q : Field) (x : P) : ℤ :=
  dirSign u * ∑ i ∈ range n, q (x+axis b (offset u i))

@[simp] theorem axis_zero (b : Bool) : axis b 0 = 0 := by cases b <;> rfl

theorem line_diff (b u : Bool) (n : ℕ) (q : Field) (x : P) :
    line b u n q (x+e b) - line b u n q x = q x - q (x-axis b (ray u n)) := by
  rw [line,line,← mul_sub,← sum_sub_distrib]
  cases u
  · have he (i : ℕ) : x+e b+axis b (offset false i) = x+axis b ((↑(i+1:ℕ)):ℤ) := by
      cases b <;> simp [e,axis,offset,Prod.ext_iff] <;> omega
    have hh : x-axis b (ray false n) = x+axis b n := by cases b <;> simp [axis,ray,sub_eq_add_neg]
    simp_rw [he]
    change -1 * (∑ i ∈ range n, (q (x+axis b (↑(i+1:ℕ)))-q (x+axis b i))) = _
    rw [sum_range_sub (fun i => q (x+axis b i)),hh]
    simp
  have he (i : ℕ) : x+e b+axis b (offset true i) = x-axis b i := by
    cases b <;> simp [e,axis,offset,Prod.ext_iff] <;> omega
  have hh (i : ℕ) : x+axis b (offset true i) = x-axis b (↑(i+1:ℕ)) := by
    cases b <;> simp [axis,offset,Prod.ext_iff] <;> omega
  simp_rw [he,hh]
  rw [sum_range_sub' (fun i => q (x-axis b i))]
  simp [ray,dirSign]

theorem near_offset (b u : Bool) (x : P) {i n : ℕ} (hi : i ∈ range n) :
    Near n (x+axis b (offset u i)) x := by
  have := mem_range.mp hi
  apply near_axis
  rw [abs_le]
  unfold offset
  split <;> omega

theorem line_eq (b u : Bool) (n : ℕ) (h : ∀ y, Near n y x → q y = p y) :
    line b u n q x = line b u n p x := by
  exact congrArg _ (sum_congr rfl fun i hi => h _ (near_offset b u x hi))

theorem line_bound (b u : Bool) (n : ℕ) (q : Field) (x : P) (h : ∀ y, |q y| ≤ 2) :
    |line b u n q x| ≤ 2*(n:ℤ) := by
  have he : |dirSign u| = 1 := by cases u <;> simp [dirSign]
  rw [line,abs_mul,he,one_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h _).trans ?_)
  simp [mul_comm]


end Vortex

end Sheet
end Half
