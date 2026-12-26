module

public import Half.OddMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform even-lag Hilbert-Schmidt estimates in the two nearest even cylinders. -/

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

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


def charge (c : ℝ) := (c+1) * Real.exp (c * (Real.pi / 2)^2 * 2)

theorem charge_pos (hc : 0 ≤ c) : 0 < charge c := by unfold charge; positivity

def expense (c : ℝ) (p l : ℕ) := charge c / (↑(l+1:ℕ) * (side p:ℝ))

theorem expense_pos (hc : 0 ≤ c) (p l : ℕ) : 0 < expense c p l :=
  div_pos (charge_pos hc) (by positivity)

theorem expense_bound (hc : 0 ≤ c) (hl : 0 < l) (hi : l ≤ i)
    (hp : side p ≤ 2*(2*l+2*i+2)) :
    ∀ᶠ k in atTop, raw p k c (2*l) (2*i) ≤
      expense c p l * bulk c p ^ (2*l+2*i+2) := by
  let n := 2*l+2*i+2-4
  have hn : side n = 2*l+2*i+2 := by unfold side n; omega
  have ha : side n = 2*(l+i+1) := by omega
  have hx := odd_limit hc ha (show l < l+i+1 by omega) p
  rw [show l+i+1-1-l=i by omega] at hx
  have he := odd_budget hc ha (show 2*l+1 ≤ l+i+1 by omega) p
  have h₁ := mul_lt_mul_of_pos_right (he.trans_lt (lt_add_one _)) (freeZ_pos 0 c n p)
  rw [mul_assoc] at h₁
  filter_upwards [(hx.const_mul (↑(l+1:ℕ):ℝ)).eventually_lt_const h₁] with k hk
  have hz := charge_le hc (by exact_mod_cast (show side p ≤ 2*side n by omega) :
    (side p:ℝ) ≤ 2*(side n:ℝ))
  rw [raw_even,expense,charge,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← hn]
  linarith only [hk,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ c+1)]

section
variable {I : Type} [Fintype I] {w a b : I → ℝ}

theorem sch (hw : ∀ z, 0 ≤ w z) (l i j : ℕ) :
    (∑ z, w z * |a z ^ (2*l) * b z ^ (i+j)|)^2 ≤
      (∑ z, w z * (a z ^ (2*l) * b z ^ (2*i))) *
      ∑ z, w z * (a z ^ (2*l) * b z ^ (2*j)) := by
  let f (i : ℕ) (z : I) := Real.sqrt (w z) * |a z ^ l| * |b z ^ i|
  have he (z) (i j : ℕ) :
      f i z * f j z = w z * |a z ^ (2*l) * b z ^ (i+j)| := by
    unfold f
    rw [abs_mul,pow_add,abs_mul,two_mul,pow_add,abs_mul,← Real.sq_sqrt (hw z),Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have hh (z) (i : ℕ) : f i z ^ 2 = w z * (a z ^ (2*l) * b z ^ (2*i)) := by
    rw [sq,he,← two_mul,abs_of_nonneg (mul_nonneg (Even.pow_nonneg (even_two_mul _) _)
      (Even.pow_nonneg (even_two_mul _) _))]
  simpa only [he,hh] using sum_mul_sq_le_sq_mul_sq univ (f i) (f j)

end

end Wave

end Clock
end Half
