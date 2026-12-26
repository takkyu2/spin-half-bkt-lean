module

public import Half.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing adjacent columns. Off-diagonal terms have a definite sign without positivity of the spectrum. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {m i j : ℕ}

def duo (i : ℕ) (a : Web n p k) := band (2*i) 2 a

theorem pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ z ∈ range (2*m), f z = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

def phaseAt (q : ℝ) (i : ℕ) := q * (2 * (i:ℝ))

theorem steps (hm : side n = 2*m) (a : Web n p k) (q : ℝ) (f : ℝ → ℝ) :
    run (fun x => f (stair q x)) a =
      ∑ i ∈ range m, f (phaseAt q i) * duo i a := by
  rw [run,coord_sum,congrArg range hm,pairs]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [duo,band_range (by omega),sum_range_succ,sum_range_succ,sum_range_zero]
  simp only [stair,ZMod.val_natCast_of_lt (by omega : 2*i < side n),
    ZMod.val_natCast_of_lt (by omega : 2*i+1 < side n),
    show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega,zero_add,Nat.add_zero,row,
    phaseAt,mul_add]
  simp only [Nat.cast_mul,Nat.cast_ofNat]

theorem wind_duo (hm : side n = 2*m) (a : Web n p k) :
    winding a = ∑ i ∈ range m, duo i a := by
  simpa [run,winding] using steps hm a 0 (fun _ => 1)

theorem outer (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range m, f i)^2 = ∑ i ∈ range m, ∑ j ∈ range m, f i * f j := by
  rw [sq,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => Finset.mul_sum ..

def pairTerm (c : ℝ) (n p k : ℕ) (q : ℝ) (i j : ℕ) :=
  (Real.cos (phaseAt q j - phaseAt q i) - 1) *
    avg c n p k (fun a => duo i a * duo j a)

theorem pair_expand (hm : side n = 2*m) (c : ℝ) (p k : ℕ) (q : ℝ) :
    avg c n p k (fun a => amp (stair q) a) - avg c n p k (fun a => winding a ^ 2) =
      ∑ i ∈ range m, ∑ j ∈ range m, pairTerm c n p k q i j := by
  have h (a : Web n p k) : amp (stair q) a - winding a ^ 2 =
      ∑ i ∈ range m, ∑ j ∈ range m, (Real.cos (phaseAt q j - phaseAt q i) - 1) *
        (duo i a * duo j a) := by
    rw [amp,steps hm,steps hm,wind_duo hm,outer,outer,outer,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Real.cos_sub]; ring
  rw [← avg_sub]
  simp only [h,avg_sum,avg_mul,pairTerm]

theorem pair_sign (hc : 0 ≤ c) (hm : side n = 2*m) (hi : i < m) (hj : j < m) (h : i ≠ j)
    (p k : ℕ) : avg c n p k (fun a => duo i a * duo j a) ≤ 0 := by
  have hn : Even (side n) := hm ▸ even_two_mul _
  rcases lt_or_gt_of_ne h with h|h
  · exact band_neg hc i j 2 hn (by decide) (by omega) (by omega) p k
  simp_rw [mul_comm (duo i _)]
  exact band_neg hc j i 2 hn (by decide) (by omega) (by omega) p k

theorem pair_positive (hc : 0 ≤ c) (hm : side n = 2*m) (hi : i < m) (hj : j < m)
    (p k : ℕ) (q : ℝ) : 0 ≤ pairTerm c n p k q i j := by
  by_cases h : i = j
  · simp [pairTerm,h]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))
    (pair_sign hc hm hi hj h p k)

theorem far_cos (h₁ : side n + 8*i ≤ 8*j) (h₂ : 8*j ≤ 3*side n + 8*i) :
    Real.cos (phaseAt (first n) j - phaseAt (first n) i) ≤ 0 := by
  have e := side_pos n
  have l : (side n:ℝ)+8*i ≤ 8*j := by exact_mod_cast h₁
  have r : 8*(j:ℝ) ≤ 3*side n+8*i := by exact_mod_cast h₂
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · unfold phaseAt first
    field_simp
    linarith only [l]
  unfold phaseAt first
  rw [show Real.pi + Real.pi/2 = 3*Real.pi/2 by ring]
  field_simp
  linarith only [r]

end Clock
end Half
