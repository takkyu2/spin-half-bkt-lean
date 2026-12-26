module

public import Half.ModeCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Fourier test with the true, possibly external, endpoints of the outgoing bonds. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


theorem parts {I : Type} [Fintype I] [AddCommGroup I] (w v : I → ℝ) (s : I) :
    ∑ y, (w y - w (y+s)) * (v y - v (y+s)) =
      ∑ y, ((w y - w (y+s)) + (w y - w (y-s))) * v y := by
  simp only [mul_sub,sum_sub_distrib,add_mul,sum_add_distrib]
  rw [shift_right v (fun y => w y - w (y+s)) s]
  simp only [sub_add_cancel,sub_mul,sum_sub_distrib]
  ring

def jump (v : G n → ℝ) (out : Bool → G n → ℝ) (b : Bool) (y : G n) :=
  v (y+step b) - out b y

def trial (k : G n) (t : Bool) (v : G n → ℝ) (out : Bool → G n → ℝ) :=
  ∑ b, ∑ y, (φ k t y - φ k t (y+step b)) * (v y - out b y)

theorem trial_split (k : G n) (t : Bool) (v : G n → ℝ) (out : Bool → G n → ℝ) :
    trial k t v out = 4 * (1-γ k) * coef k t v + divCoef k t (jump v out) := by
  let h (b : Bool) (y : G n) := ((φ k t y - φ k t (y+step b)) +
      (φ k t y - φ k t (y-step b))) * v y
  have he : 4*(1-γ k) * coef k t v = ∑ b, ∑ y, h b y := by
    rw [sum_comm]
    simp only [h,← Finset.sum_mul,phi_lap,coef,Finset.mul_sum,mul_assoc]
  rw [trial,he,divCoef,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold h
  rw [← parts (φ k t) v (step b),slope,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [jump]; ring

def mixed (K : ℕ) (k : G n) (t : Bool) (v : G n → ℝ) (out : Bool → G n → ℝ) :=
  (A K (γ k) * coef k t v) * (B K (γ k) * trial k t v out)

theorem mixed_sum (K : ℕ) (v : G n → ℝ) (out : Bool → G n → ℝ) :
    ∑ k, ∑ t, mixed K k t v out =
      (n:ℝ)^2 * ((∑ y, v y ^2)/2 + (∑ b, ∑ y, v y * v (y+step b))/4) -
      low K v + leak K v (jump v out) := by
  rw [← weighted,low,leak,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [spec,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [mixed,trial_split,← sub_mul,← product K (abs_gamma k)]
  ring

theorem gradient_price (k : G n) :
    ∑ t, (∑ b, ∑ y, (φ k t y - φ k t (y+step b))^2) =
      (n:ℝ)^2 * (4*(1-γ k)) := by
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext b
    rw [sum_comm]
  rw [sum_comm]
  simp only [phi_price,sum_const,card_univ,nsmul_eq_mul,card,Nat.cast_pow]

end Modes
end Half
