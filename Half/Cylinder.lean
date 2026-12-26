module

public import Half.Aspect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Uniform cylinder normalization by doubling. The pressure remainder is linear in the aspect ratio. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Cylinder

variable {n p s : ℕ} {c r : ℝ}

def roots (c : ℝ) (p : ℕ) := {r : ℝ | 0 < r ∧ ∃ n, Even (side n) ∧ freeZ 0 c n p = r ^ side n}

def bulk (c : ℝ) (p : ℕ) := sInf (roots c p)
def tax (c : ℝ) (p : ℕ) := c * (Real.pi/2)^2 * side p

theorem tax_nn (hc : 0 ≤ c) (p : ℕ) : 0 ≤ tax c p := by unfold tax; positivity

theorem nonempty (c : ℝ) (p : ℕ) : (roots c p).Nonempty := by
  obtain ⟨r,hr,he⟩ := free_root 0 0 p c
  exact ⟨r,hr,0,by decide,he⟩

theorem bdd (c : ℝ) (p : ℕ) : BddBelow (roots c p) :=
  ⟨0,fun _ h => h.1.le⟩

def Good (c r : ℝ) (p n : ℕ) :=
  r ^ side n ≤ Real.exp (-(tax c p) / side n) * freeZ 0 c n p

theorem propagate (hc : 0 ≤ c) (hr : 0 < r) (h : Good c r p n) :
    Good c r p (twice n) := by
  have ht := tax_nn hc p
  have hs := side_pos n
  have hh : Real.exp (-(tax c p) / side n) * freeZ 0 c n p ^ 2 ≤ freeZ 0 c (twice n) p := by
    have hh := ratio_cost hc n p
    rw [ratio,le_div_iff₀ (pow_pos (freeZ_pos ..) _)] at hh
    convert hh using 3
    unfold tax
    ring
  unfold Good at *
  rw [side_twice,mul_comm (2:ℕ),pow_mul]
  apply (pow_le_pow_left₀ (pow_pos hr _).le h 2).trans
  rw [mul_pow,sq (Real.exp _),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  apply mul_le_mul_of_nonneg_right _ (freeZ_pos ..).le
  rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

theorem good_le (hc : 0 ≤ c) (hr : 0 < r) (h : Good c r p n) : r ≤ bulk c p := by
  apply le_csInf (nonempty ..)
  rintro z ⟨hz,l,hl,he⟩
  have hg (j : ℕ) : ∃ t, j ≤ side t ∧ Good c r p t := by
    induction j with
    | zero => exact ⟨n,Nat.zero_le _,h⟩
    | succ j ih =>
      obtain ⟨t,ht,hh⟩ := ih
      exact ⟨twice t,by rw [side_twice]; have := side_ne_zero t; omega,propagate hc hr hh⟩
  obtain ⟨t,ht,hh⟩ := hg (side l)
  have hp : r ^ side t ≤ z ^ side t := by
    refine le_trans hh (le_trans (mul_le_of_le_one_left (freeZ_pos ..).le ?_)
      (box_upper hc hl ht hz he 0))
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (tax_nn hc p)) (side_pos _).le)
  exact le_of_not_gt fun h' => (pow_lt_pow_left₀ h' hz.le (side_ne_zero t)).not_ge hp

theorem adjusted (hc : 0 ≤ c) (hr : 0 < r) (he : freeZ 0 c n p = r ^ side n) :
    r * Real.exp (-tax c p / (side n:ℝ)^2) ≤ bulk c p := by
  apply good_le (n := n) hc (by positivity)
  unfold Good
  rw [he,mul_pow,← Real.exp_nat_mul,mul_comm (r ^ side n)]
  have hn := side_pos n
  rw [show (side n:ℝ) * (-tax c p / (side n:ℝ)^2) = -tax c p / side n by field_simp]

theorem bulk_pos (hc : 0 ≤ c) (p : ℕ) : 0 < bulk c p := by
  obtain ⟨r,hr,he⟩ := free_root 0 0 p c
  exact lt_of_lt_of_le (by positivity) (adjusted hc hr he)

theorem price (hc : 0 ≤ c) (n p : ℕ) :
    freeZ 0 c n p ≤ Real.exp (tax c p / side n) * bulk c p ^ side n := by
  obtain ⟨r,hr,he⟩ := free_root 0 n p c
  have ht := pow_le_pow_left₀ (by positivity) (adjusted hc hr he) (side n)
  have hn := side_pos n
  rw [mul_pow,← he,← Real.exp_nat_mul,
    show (side n:ℝ) * (-tax c p / (side n:ℝ)^2) = -(tax c p / side n) by field_simp,
    Real.exp_neg,mul_comm,inv_mul_le_iff₀ (Real.exp_pos _)] at ht
  exact ht

theorem floor (hc : 0 ≤ c) (n p : ℕ) : bulk c p ^ side n ≤ freeZ 0 c n p := by
  obtain ⟨r,hr,he⟩ := free_root 0 (twice n) p c
  have hr' : bulk c p ≤ r :=
    csInf_le (bdd ..) ⟨hr,twice n,by rw [side_twice]; exact even_two_mul _,he⟩
  have hh := (pow_le_pow_left₀ (bulk_pos hc _).le hr' (side (twice n))).trans_eq he.symm
  rw [side_twice,mul_comm (2:ℕ),pow_mul] at hh
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (freeZ_pos ..).le (by decide : 2 ≠ 0)).not_ge
    (hh.trans (double_upper hc ..))

end Cylinder
end Half
