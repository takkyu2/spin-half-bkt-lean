module

public import Half.Picker
public import Half.Adaptive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Cylinder costs for a compensated tilt in a selected band. -/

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


def rate (c : ℝ) := 1 + c*(Real.pi/2)^2
def toll (c : ℝ) (p h : ℕ) := Real.exp (rate c * side p / h)
def limitSq (c : ℝ) (p h l : ℕ) := toll c p h * bulk c p ^ (2*l)
def penalty (c : ℝ) (h : ℕ) (t : Coord p → ℝ) := c*h*∑ y, t y ^ 2

theorem limit_pos (hc : 0 ≤ c) (p h l : ℕ) : 0 < limitSq c p h l :=
  mul_pos (Real.exp_pos _) (pow_pos (bulk_pos hc _) _)

theorem cylinder_lt (hc : 0 ≤ c) (hh : 0 < h) (hn : h ≤ side n) (p : ℕ) :
    freeZ 0 c n p < toll c p h * bulk c p ^ side n := by
  refine (Cylinder.price hc n p).trans_lt (mul_lt_mul_of_pos_right ?_ (pow_pos (bulk_pos hc _) _))
  apply Real.exp_lt_exp.mpr
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (tax_nn hc p)
    (by exact_mod_cast hh : (0:ℝ) < h) (by exact_mod_cast hn : (h:ℝ) ≤ side n)) ?_
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (lt_add_of_pos_left _ zero_lt_one) (side_pos p)) (by positivity)

theorem clear_price (hc : 0 ≤ c) (hh : 0 < h) (hl : 2 ≤ l) (hhl : h ≤ 2*l) (p : ℕ) :
    ∀ᶠ k in atTop, size2 (bare p k c ^ l) ≤ limitSq c p h l := by
  let n := 2*l-4
  have hn : side n = 2*l := by unfold n side; omega
  have he := cylinder_lt hc hh (by omega : h ≤ side n) p
  filter_upwards [(empty c n p).eventually_lt_const he] with k hk
  rw [← trace_bare hc,hn] at hk
  rw [size2,transpose_pow,(bare_symm ..).eq,← pow_add,← two_mul]
  exact hk.le

def income (c : ℝ) (h : ℕ) (t : Coord p → ℝ) (w : List (Ribbon p k)) :=
  Real.exp ((∑ y, t y * raw h w y) - penalty c h t)

theorem income_eq (c : ℝ) (h k : ℕ) (t : Coord p → ℝ) :
    sumPaths (2*h) c (income (k := k) c h t) =
      Real.exp (-penalty c h t) • charged k c h t := by
  simp only [charged,sumPaths,Finset.smul_sum,income,payout,smul_smul,← Real.exp_add]
  simp only [sub_eq_add_neg,add_comm]

theorem income_price (hc : 0 ≤ c) (hh : 0 < h) {t : Coord p → ℝ} (ht : ∀ y, |t y| ≤ 1) :
    ∀ᶠ k in atTop, size2 (sumPaths (2*h) c (income (k := k) c h t)) ≤ limitSq c p h (2*h) := by
  let n := 4*h-4
  have hn : side n = 4*h := by unfold side n; omega
  let f := picker n 0 (2*h) t
  have he := tilt_le hc (picker_le ht n 0 (2*h))
  rw [div_le_iff₀ (freeZ_pos ..),picker_cost (by omega),
      show c * ((↑(2*h:ℕ):ℝ)*∑ y, t y ^ 2) = 2*penalty c h t by unfold penalty; push_cast; ring] at he
  have hz := he.trans_lt (mul_lt_mul_of_pos_left (cylinder_lt hc hh (by omega : h ≤ side n) p)
    (Real.exp_pos _))
  filter_upwards [(mgf c f).eventually_lt_const hz] with k hk
  rw [income_eq,size2,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.exp_add,← size2,charged_size hc hn,
    show -penalty c h t + -penalty c h t = -(2*penalty c h t) by ring,
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),limitSq,show 2*(2*h) = side n by omega]
  exact hk.le

end Cut


end Clock
end Half
