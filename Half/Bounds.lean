module

public import Half.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pointwise plane bounds and a near-sharp axial estimate at every temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {b : ℝ}

theorem green_pm (n : ℕ) (b : ℝ) (z : ℤ × ℤ) :
    green b (imagePt n z) = green b (atRect n n (z.1.natAbs,z.2.natAbs)) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [green_scalar,green,← G_equal]
  rfl

theorem radial (z : ℤ × ℤ) :
    ∀ᶠ n in atTop, R (atRect n n (z.1.natAbs,z.2.natAbs)) = maxNorm z := by
  filter_upwards [eventually_ge_atTop (2*maxNorm z)] with n hn
  have h (k : ℕ) (hk : k ≤ maxNorm z) : rad (k:Coord n) = k := by
    rw [rad,ZMod.val_natCast_of_lt (by unfold side; omega),min_eq_left (by unfold side; omega)]
  exact congrArg₂ max (h _ (le_max_left ..)) (h _ (le_max_right ..))

theorem plane_power (hb : 0 < b) (z : ℤ × ℤ) :
    plane b z ≤ (1 + (maxNorm z:ℝ)) ^ (-exponent 0 (1/2) b) := by
  apply le_of_tendsto (plane_limit hb z)
  filter_upwards [radial z] with n hn
  rw [green_pm,green,← hn]
  simpa only [show cap 0 = 1 by norm_num [cap,spin],one_pow,one_mul] using
    power_upper (by norm_num : 0 ≤ (1:ℝ)/2) hb.le 0 (atRect n n (z.1.natAbs,z.2.natAbs))

theorem plane_exp (hb : 0 < b) {r : ℝ} (hr : 0 < r) (h : r < μ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, plane b z ≤ C * Real.exp (-r * maxNorm z) := by
  obtain ⟨C,hC,hx⟩ := massive (by norm_num) hb hr h
  refine ⟨C,hC,fun z => le_of_tendsto (plane_limit hb z) ?_⟩
  filter_upwards [radial z] with n hn
  rw [green_pm,green,← hn]
  exact (hx n).1 _

def axisPlane (b : ℝ) (k : ℕ) := plane b (k,0)

theorem axis_limit (hb : 0 < b) (k : ℕ) :
    Tendsto (fun n => equalCorr 0 (b*(1/2)) 0 (pointX n k)) atTop (𝓝 (2*axisPlane b k)) := by
  refine ((plane_limit hb (k,0)).const_mul 2).congr' (Eventually.of_forall fun n => ?_)
  simp [imagePt,green,pointX,G_equal]

theorem plane_axis_lower (hb : 0 < b) (k : ℕ) :
    Real.exp (-(μ b) * (k+1:ℝ)) ≤ (2 * shellCost 0 (b*(1/2))) * (k+1:ℝ) * axisPlane b k := by
  let D := shellCost 0 (b*(1/2)) * (k+1:ℝ)
  have hD : 0 < D := mul_pos (shell_pos ..) (by positivity)
  have hp : 0 ≤ 2 * axisPlane b k := ge_of_tendsto (axis_limit hb k)
    (Eventually.of_forall fun n => equal_nn (by positivity) _ _ _)
  by_contra! he
  have hl : 2 * axisPlane b k < Real.exp (-(μ b)*(k+1:ℝ)) / D := by
    rw [lt_div_iff₀ hD]
    unfold D
    linarith only [he]
  obtain ⟨B,hB,hB'⟩ := exists_between hl
  rw [lt_div_iff₀ hD,mul_comm] at hB'
  exact hB'.not_ge (no_small_rim hb (hp.trans hB.le) ((axis_limit hb k).eventually_le_const hB))

theorem axis_pos (hb : 0 < b) (k : ℕ) : 0 < axisPlane b k :=
  pos_of_mul_pos_right ((Real.exp_pos _).trans_le (plane_axis_lower hb k))
    (by have := shell_pos 0 (b*(1/2)); positivity)

end Half
