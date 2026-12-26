module

public import Half.Address
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cumulative routing of a zero-sum test on an interval. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable {a m l p : ℕ} [NeZero n] [NeZero a] [NeZero m] [NeZero l] [NeZero p]


theorem residues {V : Type} [AddCommMonoid V] (f : ZMod a → V) :
    ∑ i, f i = ∑ i ∈ range a, f (i : ZMod a) := by
  let g (i : Fin a) := (i.val : ZMod a)
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => Fin.ext ?_,by simp⟩
    have he := congrArg ZMod.val h
    simpa only [g,ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using he
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (Equiv.ofBijective g hg) f).symm

def prefixSum (f : ZMod a → ℝ) (j : ℕ) := ∑ t ∈ range j, f (t : ZMod a)
def line (f : ZMod a → ℝ) (i : ZMod a) := prefixSum f (i.val+1)

omit [NeZero a] in
theorem telescope (f v : ZMod a → ℝ) (n : ℕ) :
    (∑ i ∈ range n, prefixSum f (i+1) * (v i - v ((i:ZMod a)+1))) =
      (∑ i ∈ range n, f i * v i) - prefixSum f n * v n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,Nat.cast_succ,
      show prefixSum f (n+1) = prefixSum f n + f n from sum_range_succ _ n]
    ring

theorem line_id {f : ZMod a → ℝ} (h : ∑ i, f i = 0) (v : ZMod a → ℝ) :
    ∑ i, line f i * (v i - v (i+1)) = ∑ i, f i * v i := by
  rw [residues] at h
  rw [residues,residues (fun i => f i * v i)]
  have ht := telescope f v a
  rw [show prefixSum f a = 0 from h,zero_mul,sub_zero] at ht
  refine Eq.trans ?_ ht
  exact sum_congr rfl fun i hi => by rw [line,ZMod.val_natCast_of_lt (mem_range.mp hi)]

theorem line_end {f : ZMod a → ℝ} (h : ∑ i, f i = 0) {i : ZMod a} (hi : ¬i.val+1 < a) :
    line f i = 0 := by
  rw [line,show i.val+1 = a by have := ZMod.val_lt i; omega,prefixSum,← residues f,h]

theorem line_bound {f : ZMod a → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) (i : ZMod a) :
    |line f i| ≤ a * M := by
  have hm := (abs_nonneg _).trans (h i)
  unfold line prefixSum
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (s := range (i.val+1)) (fun j _ => h (↑j))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ a from ZMod.val_lt i)) hm

def rowAvg (f : G a → ℝ) (j : ZMod a) := (∑ i, f (i,j))/a

theorem row_sum (f : G a → ℝ) (j : ZMod a) :
    ∑ i, (f (i,j) - rowAvg f j) = 0 := by
  have ha := NeZero.pos a
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,rowAvg,mul_div_cancel₀ _
    (by positivity),sub_self]

theorem col_sum {f : G a → ℝ} (h : ∑ y, f y = 0) : ∑ j, rowAvg f j = 0 := by
  unfold rowAvg
  rw [← Finset.sum_div,sum_comm,← Fintype.sum_prod_type f,h,zero_div]

theorem row_bound {f : G a → ℝ} {M : ℝ} (h : ∀ y, |f y| ≤ M) (j : ZMod a) :
    |rowAvg f j| ≤ M := by
  have ha := NeZero.pos a
  rw [rowAvg,abs_div,abs_of_pos (show 0 < (a:ℝ) by positivity),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun i _ => h (i,j))).trans ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

end Modes
end Half
