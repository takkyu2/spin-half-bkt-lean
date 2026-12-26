module

public import Half.SoftTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear tests supported on either color of the measurement mask. -/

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


def test (v : X → ℝ) (i : State X) := ∑ x, v x * spinValue x i

theorem test_diag (v : X → ℝ) :
    diagonal (test v) = ∑ x, v x • s x false := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [spin_d,Matrix.sum_apply,test]
  simp [spin_d,Matrix.sum_apply,diagonal_apply_ne _ h]

variable {m : X → Bool} {g : Net E X} {u : X → ℝ} {v : E → ℝ} {a : Bool}

theorem color_test (h : ∀ x, u x ≠ 0 → m x = a) :
    mask m (diagonal (test u)) = mask (fun _ => a) (diagonal (test u)) := by
  simp only [test_diag,map_sum,map_smul,mask_s]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : u x = 0
  · simp [hx]
  rw [h x hx]

theorem plain (h : Dom g r) (v : E → ℝ) (a : Bool) :
    Controlled g r (fun _ => a) (fun i => r * drive g v i) (r * cost v) := by
  intro D ρ hρ
  have hk := hρ.reframe (fun _ => a)
  rw [show mask (fun _ => a) (exchange g) = exchange g by
    cases a; exact mask_false _; exact swap_axes _] at hk
  rw [← mask_read,show diagonal (fun i => r * drive g v i) =
    r • diagonal (drive g v) by ext i j; by_cases e : i=j <;> simp [e],read_smul]
  exact hk.linear_bound h v

theorem color_control (h : Dom g r) (hc : ∀ x, u x ≠ 0 → m x = a)
    (he : test u = fun i => r * drive g v i) :
    Controlled g r m (test u) (r * cost v) := by
  intro D ρ hρ
  rw [color_test hc,he]
  exact plain h v a hρ

omit [DecidableEq X] in
theorem test_change (u : X → ℝ) {x y : X} {i j : State X} (h : Move x y i j) :
    |test u i - test u j| ≤ 2 * (|u x| + |u y|) := by
  rw [test,test,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z, (if z = x then 2 * |u z| else 0) + ∑ z, (if z = y then 2 * |u z| else 0) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro z _
      have hz := abs_sub (u z * spinValue z i) (u z * spinValue z j)
      rw [abs_mul,abs_mul,val_abs,val_abs,mul_one] at hz
      by_cases hx : z = x
      · rw [ite_eq_left hx,two_mul]
        exact hz.trans (le_add_of_nonneg_right (by split <;> positivity))
      rw [ite_eq_right hx,zero_add]
      by_cases hy : z = y
      · rw [ite_eq_left hy,two_mul]; exact hz
      simp [hy,spinValue,h z hx hy]
    _ = _ := by simp [mul_add]

def tax (g : Net E X) (u : X → ℝ) (e : E) := 2 * (|u (g e false)| + |u (g e true)|)

theorem color_mgf (hr : 0 ≤ r) (h : Dom g r) (hc : ∀ x, u x ≠ 0 → m x = a)
    (he : test u = fun i => r * drive g v i) (hu : ∀ e, tax g u e ≤ 1) :
    ∑ i, law g r m i * Real.exp (test u i / 3) ≤
      2 * Real.exp ((r*cost v + r*price (tax g u))/3) :=
  mgf hr ⟨hu,fun _ _ _ h => test_change u h⟩ (color_control h hc he)

end Polar
end Half
