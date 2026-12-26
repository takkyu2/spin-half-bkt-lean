module

public import Half.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Propagation of a small axial pair would force the twist mass to increase. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {b c B q r L : ℝ} {j k n : ℕ}

theorem iterate_axis (hc : 0 ≤ c) (hb : 0 ≤ B)
    (h : equalCorr 0 c 0 (pointX n k) ≤ B) (j : ℕ) :
    Far 0 n c (j*(k+1)) ((shellCost 0 c * (k+1:ℝ) * B)^j * shellCost 0 c) := by
  have hr : RimBound 0 n c k B := fun x hx _ => (radius_axis hc x hx).trans h
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact fun x _ => (equal_cap 0 c x).trans (shell_pair_ge ..)
  | succ j ih =>
    have := shell_pos 0 c
    rw [pow_succ',mul_assoc]
    exact iter_step hc hb (by positivity) hr ih

theorem length_envelope (j k : ℕ) (hj : 1 ≤ j) :
    (side (2*(j*(k+1))) : ℝ) ≤ (2*((k:ℝ)+1)+4)*j := by
  unfold side
  push_cast
  linarith [show (1:ℝ) ≤ j by exact_mod_cast hj]

theorem no_small_rim (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ᶠ n in atTop, equalCorr 0 (b*(1/2)) 0 (pointX n k) ≤ B) :
    Real.exp (-(μ b) * (k+1:ℝ)) ≤ shellCost 0 (b*(1/2)) * (k+1:ℝ) * B := by
  let c := b*(1/2)
  let A := shellCost 0 c
  let q := A * (k+1:ℝ) * B
  let r := Real.exp (-(μ b)*(k+1:ℝ))
  let L := c * (2*((k:ℝ)+1)+4) * (timeCost 0 c * A)
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < A := shell_pos ..
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : 0 < r := Real.exp_pos _
  by_contra! hh
  have ht : Tendsto (fun j => 2*(j*(k+1))) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with j hj
    exact hj.trans (by nlinarith)
  have hh' := tendsto_pow_const_mul_const_pow_of_lt_one 2 (sq_nonneg (q/r))
    (show (q/r)^2 < 1 by
      have h₁ := div_nonneg hq hr.le
      have h₂ := (div_lt_one hr).2 (show q < r from hh)
      nlinarith)
  have hconst := mul_pos alpha_pos (Real.exp_pos (-(μ b)*4))
  obtain ⟨j,hj₀,hj₁,hj₂⟩ := ((eventually_ge_atTop (1:ℕ)).and ((ht.eventually h).and
    ((hh'.const_mul (L^2)).eventually_lt_const
      (show L^2 * 0 < alpha * Real.exp (-(μ b)*4) by rwa [mul_zero])))).exists
  let N := 2*(j*(k+1))
  have hf : Far 0 N c (across N) (q^j*A) := by
    intro x hx
    have hk : j*(k+1) ≤ across N := by unfold across side N; omega
    exact iterate_axis hc.le hB hj₁ j x (hk.trans hx)
  have hU := helicity_far (show 0 ≤ b*(1/2) from hc.le) hf
  have hd : alpha * Real.exp (-(μ b)*side N) ≤ U 0 N (1/2) b false :=
    (mass_floor (by norm_num) hb 0 _ false).trans (D_le_U (by norm_num) hb.le ..)
  have hs : alpha * Real.exp (-(μ b)*side N) ≤ (L*j*q^j)^2 := by
    refine (hd.trans hU).trans ?_
    have := timeCost_pos 0 c
    change (c*side N*(timeCost 0 c*(q^j*A)))^2 ≤ _
    rw [show L*j*q^j = c*((2*((k:ℝ)+1)+4)*j)*(timeCost 0 c*(q^j*A)) by unfold L; ring]
    gcongr
    exact length_envelope j k hj₀
  have hR : Real.exp (-(μ b)*side N) = Real.exp (-(μ b)*4) * (r^j)^2 := by
    unfold r N side
    push_cast
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    congr 1
    ring
  rw [hR,← mul_assoc] at hs
  apply hs.not_gt
  rw [← div_lt_iff₀ (sq_pos_of_pos (pow_pos hr j)),mul_pow,mul_pow,mul_div_assoc,
    ← div_pow,← div_pow,pow_right_comm,mul_assoc]
  exact hj₂

end Half
