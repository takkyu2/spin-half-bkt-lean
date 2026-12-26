module

public import Half.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A summable error on the geometric sequence of reference squares. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n k j : ℕ} {d : Lattice} {c : ℝ}

def stepRatio (c : ℝ) := (2:ℝ)^(-exponent 0 1 c / 4)
def weight (c : ℝ) := 36 * areaCost c^21
def refSide (j : ℕ) := sampleSide (2^j)

theorem step_range (hc : 0 ≤ c) : 0 < stepRatio c ∧ stepRatio c < 1 := by
  have hp := exponent_pos zero_le_one hc 0
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

theorem exponent_small (hc : 0 ≤ c) : exponent 0 1 c ≤ 1 := by
  unfold exponent
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hc (sq_nonneg (cap 0))]

theorem error_rate (hc : 0 ≤ c) (j : ℕ) :
    meanError c (2^j) ≤ 9 * (stepRatio c ^ j)^4 := by
  have he : ((((2^j:ℕ):ℝ)) ^ (-exponent 0 1 c)) = (stepRatio c ^ j)^4 := by
    rw [stepRatio,Nat.cast_pow,Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← pow_mul,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    congr 1
    ring
  have h₀ : (1:ℝ) ≤ (↑(2^j:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^j)
  have h₁ := Real.rpow_le_rpow_of_exponent_le h₀ (neg_le_neg (exponent_small hc))
  rw [Real.rpow_neg_one,he] at h₁
  have h₂ := Real.rpow_le_one_of_one_le_of_nonpos h₀
    (neg_nonpos.mpr (exponent_pos zero_le_one hc 0).le)
  rw [he] at h₂
  rw [meanError,tailBound,he]
  nlinarith only [h₁,h₂,mul_le_of_le_one_right (by positivity : 0 ≤ (stepRatio c ^ j)^4) h₂]

theorem ref_comparison (hc : 0 ≤ c) (hd : d.1 ≤ j) (hd' : d.2 ≤ j)
    (h₀ : side (refSide j) ≤ side n) (hn : side n ≤ 4*side (refSide j)) :
    dist (scalar n c d) (scalar (refSide j) c d) ≤ weight c * stepRatio c ^ j := by
  have hw : 1 ≤ weight c := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (area_ge hc))
  have hq := (step_range hc).1
  by_cases h : d = 0
  · subst d
    have ht (l : ℕ) : scalar l c 0 = 1 := by simpa [scalar,atRect] using! equal_one c (0:Site l)
    rw [ht,ht,dist_self]
    exact mul_nonneg (zero_le_one.trans hw) (pow_pos hq _).le
  have ht := sample_compare hc (hd.trans_lt Nat.lt_two_pow_self)
    (hd'.trans_lt Nat.lt_two_pow_self) h h₀ hn
  rw [Real.dist_eq]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg (zero_le_one.trans hw) (pow_pos hq _).le)
  rw [mul_pow,show (4:ℕ) = 2*2 by rfl,pow_mul,sq_abs]
  have he := error_rate hc j
  have hp := area_pos c
  refine ht.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ hw (by decide : (2:ℕ)*2 ≠ 0))
    (by positivity : 0 ≤ (stepRatio c ^ j)^(2*2)))
  unfold weight
  rw [show (2:ℕ)*2 = 4 by rfl]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ areaCost c ^ 21 by positivity)]

theorem next_ref (j : ℕ) : side (refSide (j+1)) = 4 * side (refSide j) := by
  rw [refSide,refSide,size_sample (by positivity),size_sample (by positivity),pow_succ]
  ring

theorem ref_ge (j : ℕ) : j ≤ refSide j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := next_ref j
    unfold side at h
    omega

def scaleOf (n : ℕ) := Nat.findGreatest (fun i => refSide i ≤ n) n

theorem scale_interval (n : ℕ) :
    side (refSide (scaleOf n)) ≤ side n ∧ side n ≤ 4 * side (refSide (scaleOf n)) := by
  have h : refSide (scaleOf n) ≤ n :=
    Nat.findGreatest_spec (P := fun i => refSide i ≤ n) (Nat.zero_le n) (show refSide 0 ≤ n by simp [refSide,sampleSide])
  have h' : n < refSide (scaleOf n+1) := by
    by_contra! hn
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (scaleOf n))
      ((ref_ge _).trans hn) hn
  rw [← next_ref]
  unfold side
  omega

theorem scale_tends : Tendsto scaleOf atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (refSide k)] with n hn
  exact Nat.le_findGreatest ((ref_ge k).trans hn) hn

end Half
