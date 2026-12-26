module

public import Half.Longitudinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two equal ends of a periodic sum. Only the middle requires uniform control. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


variable {N l : ℕ}

def ends (f : ℕ → ℝ) (l : ℕ) := f 0 + 2 * ∑ i ∈ Ico 1 l, f i

theorem trim_sum {f : ℕ → ℝ} (hl : 1 ≤ l) (hn : 2*l ≤ N)
    (hs : ∀ i, 0 < i → i < N → f (N-i) = f i) :
    ∑ i ∈ range N, f i = ends f l + ∑ i ∈ Ico l (N+1-l), f i := by
  have h := sum_Ico_reflect f 1 (show l ≤ N+1 by omega)
  rw [show N+1-1=N by omega] at h
  have he : ∑ j ∈ Ico 1 l, f (N-j) = ∑ j ∈ Ico 1 l, f j :=
    sum_congr rfl fun i hi => hs i (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans_le (by omega))
  rw [he] at h
  have h₀ := sum_range_add_sum_Ico f (show 1 ≤ N by omega)
  rw [sum_range_one,← sum_Ico_consecutive f hl (by omega),
    ← sum_Ico_consecutive f (show l ≤ N+1-l by omega) (by omega),← h] at h₀
  rw [← h₀,ends]
  ring

theorem ends_converge {f : ℕ → ℕ → ℝ} (h : ∀ i, ∃ x, Tendsto (fun n => f n i) atTop (𝓝 x)) (l : ℕ) :
    ∃ r, Tendsto (fun n => ends (f n) l) atTop (𝓝 r) := by
  choose x hx using h
  exact ⟨ends x l,(hx 0).add ((tendsto_finsetSum _ (fun i _ => hx i)).const_mul _)⟩

theorem middle_tail {w f : ℕ → ℝ} (hn : 2*l ≤ N) (hw : Summable w) (hp : ∀ i, 0 ≤ w i)
    (h : ∀ i, l ≤ i → i ≤ N-l → |f i| ≤ w i + w (N-i)) :
    |∑ i ∈ Ico l (N+1-l), f i| ≤ 2 * ∑' i, w (i+l) := by
  apply (abs_sum_le_sum_abs ..).trans
  have he := sum_le_sum (s := Ico l (N+1-l)) fun i hi =>
    h i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)
  rw [sum_add_distrib,sum_Ico_reflect w l (show N+1-l ≤ N+1 by omega),
    show N+1-(N+1-l)=l by omega,← two_mul,sum_Ico_eq_sum_range w] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [add_comm l]
  exact ((summable_nat_add_iff l).mpr hw).sum_le_tsum _ (fun _ _ => hp _)


end Clock
end Half
