module

public import Half.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The uniform strip estimate at the limit in clock depth. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}

variable {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {F G : ∀ k, Mat (J k) ℝ} {l : ℕ → ℝ}

variable {Ω : Type} {f g : Ω → ℝ}

namespace Kit

variable {K : Kit J Ω}


theorem Odd.scale (ho : K.Odd f) (x : ℝ) : K.Odd (x • f) := by
  intro k g
  simpa only [Function.comp_def,Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg]
    using! ho k (fun t => g (x*t))

theorem Odd.remove (ho : K.Odd f) (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : 0 ≤ y) (hs : Small y)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → K.costs (t • f) (y^3+d*t^2))
    (hx : 0 < x) (hx' : x ≤ 1) :
    K.costs (x • f) ((d+10^5*y)*x^2) := by
  rcases le_total x y with hxy|hyx
  · have hp := hx.trans_le hxy
    have hu := h 1 zero_lt_one le_rfl
    rw [one_smul] at hu
    have h₀ := both_estimate hu ho (by
      rw [one_pow,mul_one]
      linarith only [hd',pow_le_one₀ hp.le hs.le (n := 3)])
    apply below_of_scaled K.pos (Real.exp_pos _)
    intro s he
    have hv := Slow.normal (h y hp hs.le) he (Real.exp_pos _)
    have hb : y ≤ 1/2 := le_trans hs (by norm_num)
    filter_upwards [ho.profile h₀ he,taylor h₀ he hp hb,taylor h₀ he hx (hxy.trans hb),hv]
      with k hk ht hu hv
    exact hk.improve hu ht hd hd' hx hxy hs hv
  apply (h x hx hx').mono
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx 2) hy,
      mul_nonneg hy (sq_nonneg x)]

theorem Odd.tiny (ho : K.Odd f) (hy : 0 ≤ y) (hs : Small y)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → K.costs (t • f) (y^3)) :
    K.costs f (10^5*y) := by
  have h₁ : ∀ t : ℝ, 0 < t → t ≤ 1 → K.costs (t • f) (y^3+0*t^2) := by simpa using h
  simpa using ho.remove le_rfl zero_le_one hy hs h₁ zero_lt_one le_rfl

theorem Odd.transfer (ho : K.Odd f) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hy : 0 ≤ y) (hs : Small y) (hx : 0 < x)
    (h : ∀ t : ℝ, 0 < t → t ≤ max 1 x → K.costs ((t/x) • f) (y^3+d*t^2)) :
    K.costs f ((d+10^5*y)*x^2) := by
  have he : ∀ t, 0 < t → t ≤ max 1 x → K.costs (t • (x⁻¹ • f)) (y^3+d*t^2) := by
    simpa only [div_eq_mul_inv,smul_smul] using h
  rcases le_total x 1 with h₁|h₁
  · have hh := (ho.scale x⁻¹).remove hd hd' hy hs
      (fun t ht ht' => he t ht (le_max_of_le_left ht')) hx h₁
    rwa [smul_inv_smul₀ hx.ne'] at hh
  have hh := h x hx (le_max_right ..)
  rw [div_self hx.ne',one_smul] at hh
  apply hh.mono
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy (hs.le.trans h₁) 2) hy,mul_nonneg hy (sq_nonneg x)]

end Kit
end Form
end Half
