module

public import Half.Scalar
public import Half.TapGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescaling the weak measurements and the fields. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]


def times (d : ℝ) (f : U → X → ℝ) (u : U) (x : X) := d * f u x

variable {g : Net E X} {ρ : M X} {f : U → X → ℝ} {v : U → E → ℝ} {d L D : ℝ}

omit [Fintype U] [Fintype E] in
theorem Separate.times (h : Separate v) (d : ℝ) : Separate (Polar.times d v) := by
  intro e i j hij
  rw [Polar.times,Polar.times,mul_mul_mul_comm,h e i j hij,mul_zero]

omit [DecidableEq X] [Fintype U] in
theorem times_test (d : ℝ) (f : U → X → ℝ) (u : U) (i : State X) :
    test (times d f u) i = d * test (f u) i := by
  simp [times,test,Finset.mul_sum,mul_assoc]

omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem times_drive (d : ℝ) (g : Net E X) (v : U → E → ℝ) (u : U) (i : State X) :
    drive g (times d v u) i = d * drive g (v u) i := by
  simp [times,drive,Finset.mul_sum,mul_assoc]

omit [Fintype U] in
theorem times_cost (d : ℝ) (v : U → E → ℝ) (u : U) : cost (times d v u) = d^2 * cost (v u) := by
  simp only [times,cost,mul_pow,← Finset.mul_sum,mul_div_assoc]

omit [Fintype X] [DecidableEq X] in
theorem times_siteSq (d : ℝ) (f : U → X → ℝ) (x : X) :
    siteSq (times d f) x = d^2 * siteSq f x := by simp [times,siteSq,mul_pow,Finset.mul_sum]

omit [DecidableEq X] in
theorem times_weight (d : ℝ) (f : U → X → ℝ) : weightSq (times d f) = d^2 * weightSq f := by
  simp [weightSq,times_siteSq,Finset.mul_sum]

omit [Fintype U] in
theorem times_charge (d : ℝ) (g : Net E X) (ρ : M X) (f : U → X → ℝ) (u : U) :
    charge g ρ (times d f u) = d^2 * charge g ρ (f u) := by
  rw [charge,charge,Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [lead,times,read_add,read_smul]
  ring

def pairing (g : Net E X) (ρ : M X) (f : X → ℝ) (v : E → ℝ) :=
  avg ρ (fun i => test f i * drive g v i)

theorem signal_bound (h : Density ρ) (hd : 0 ≤ d)
    (hf : ∀ u i, |test (f u) i| ≤ L) (hv : ∀ u i, |drive g (v u) i| ≤ L) :
    d^2 * (∑ u, pairing g ρ (f u) (v u)) ≤
      read ρ (diagonal (signal g (fun u => test (times d f u)) (times d v))) +
        Fintype.card U * (2 * d^4 * L^4) := by
  unfold signal
  rw [avg_read,avg_sum,Finset.mul_sum,← card_univ,← nsmul_eq_mul,← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [pairing,← avg_mul,← h.const (2 * d ^ 4 * L ^ 4),← avg_add]
  apply h.le
  intro i
  simp only [times_test,times_drive]
  have hx := sin_error (d * test (f u) i)
  rw [abs_mul,abs_of_nonneg hd] at hx
  have hh := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg hd (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hf u i) hd) 3) (by norm_num))
  have he := mul_le_mul hh (mul_le_mul_of_nonneg_left (hv u i) hd)
    (mul_nonneg hd (abs_nonneg _)) ((abs_nonneg _).trans hh)
  have ht := (abs_le.mp (show |(Real.sin (d * test (f u) i) - d * test (f u) i) *
      (d * drive g (v u) i)| ≤ (2*(d*L)^3) * (d*L) by
        rw [abs_mul,abs_mul d,abs_of_nonneg hd]; exact he)).1
  linarith

end Polar
end Half
