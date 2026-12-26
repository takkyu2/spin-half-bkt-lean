module

public import Half.SquareRoute
public import Half.ModeCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Projecting onto aligned subcells and routing the remainder. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable {a m l p : ℕ} [NeZero n] [NeZero a] [NeZero m] [NeZero l] [NeZero p]


def mean (v : G a → ℝ) : ℝ := (∑ y, v y) / (a:ℝ)^2

theorem sum_mean (v : G a → ℝ) : (a:ℝ)^2 * mean v = ∑ y, v y := by
  have ha := NeZero.pos a
  rw [mean,mul_div_cancel₀ _ (by positivity)]

theorem mean_bound {v : G a → ℝ} (h : ∀ y, |v y| ≤ 1) : |mean v| ≤ 1 := by
  have ha := NeZero.pos a
  unfold mean
  rw [abs_div,abs_of_nonneg (sq_nonneg (a:ℝ)),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => h y)).trans ?_)
  simp only [sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_pow,mul_one,one_mul,le_refl]

def replicateAt (h : n = a*m) (f : G m → G a → ℝ) (x : G n) :=
  let z := (tiled h h).symm x
  f z.1 z.2

theorem on_cell (h : n = a*m) (f : G m → G a → ℝ) (z : G m) (y : G a) :
    replicateAt h f (cell h h z y) = f z y := by
  change replicateAt h f (tiled h h (z,y)) = _
  simp [replicateAt]

def localize (h : n = a*m) (v : G n → ℝ) (z : G m) (y : G a) := v (cell h h z y)
def coarseAt (h : n = a*m) (v : G n → ℝ) :=
  replicateAt h (fun z _ => mean (localize h v z))

def residual (h : n = a*m) (v : G n → ℝ) (z : G m) (y : G a) :=
  localize h v z y - mean (localize h v z)

theorem residual_zero (h : n = a*m) (v : G n → ℝ) (z : G m) :
    ∑ y, residual h v z y = 0 := by
  simp only [residual,sum_sub_distrib,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_pow,
    sum_mean,sub_self]

def routing (h : n = a*m) (v : G n → ℝ) (b : Bool) :=
  replicateAt h (fun z => route (residual h v z) b)

theorem routing_price (h : n = a*m) {v : G n → ℝ} (hv : ∀ x, |v x| ≤ 1) :
    norm2 (routing h v) ≤ 32 * (a:ℝ)^2 * (n:ℝ)^2 := by
  have he (z : G m) (y : G a) : |residual h v z y| ≤ 2 := by
    have hh (x : G a) : |localize h v z x| ≤ 1 := hv _
    exact (abs_sub ..).trans ((add_le_add (hh y) (mean_bound hh)).trans (by norm_num))
  unfold norm2 routing
  conv_lhs => arg 2; ext b; rw [tiling_sum h h]
  simp only [on_cell]
  rw [sum_comm]
  apply (sum_le_sum (fun z _ => route_price (he z))).trans
  simp only [sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_pow]
  rw [show (n:ℝ) = a*m by exact_mod_cast h]
  exact le_of_eq (by ring)

theorem coarse_sq (h : n = a*m) (v : G n → ℝ) :
    ∑ x, (coarseAt h v x)^2 = (a:ℝ)^2 * ∑ z, mean (localize h v z)^2 := by
  rw [tiling_sum h h]
  simp only [coarseAt,on_cell,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_pow,Finset.mul_sum]

end Modes
end Half
