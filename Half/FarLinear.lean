module

public import Half.Kinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! A linear obstruction to small correlations outside any box. The initial step starts beyond the rim. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {m n k j : ℕ} {c J β B : ℝ}

theorem iterate_far (hc : 0 ≤ c) (hB : 0 ≤ B) (h : Far m n c k B)
    (hs : shellCost m c * (k+1:ℝ) * B ≤ 1/64) (hj : 1 ≤ j) :
    ∃ M : ℝ, 0 ≤ M ∧ Far m n c (j*(k+1)) M ∧
      ((j:ℝ)+1)*shellCost m c*(k+1:ℝ)*M ≤ 1/32 := by
  let A := shellCost m c
  let f := A * (k+1:ℝ) * B
  have ha := shell_pos m c
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg ha.le (by positivity)) hB
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨B,hB,fun x hx => h x (by simpa using Nat.le_trans (by simp : k ≤ 1*(k+1)) hx),?_⟩
    rw [Nat.cast_one]
    linarith only [hs]
  | succ j hj ih =>
    obtain ⟨M,hm,hfar,he⟩ := ih
    have hr : RimBound m n c k B := fun x hx _ => h x hx
    refine ⟨f*M,mul_nonneg hf hm,iter_step hc hB hm hr hfar,?_⟩
    rw [Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ ((j:ℝ)+1+1)*shellCost m c*(k+1:ℝ)*M by positivity)
    have hle : 0 ≤ (j:ℝ)*shellCost m c*(k+1:ℝ)*M := by positivity
    unfold f A
    linarith only [hmul,he,hle]

def linearCost (m : ℕ) (c : ℝ) := 1 / (64 * shellCost m c)

theorem linear_pos (m : ℕ) (c : ℝ) : 0 < linearCost m c :=
  div_pos one_pos (mul_pos (by norm_num) (shell_pos ..))

theorem far_linear (hc : 0 ≤ β*J) (hu : 2/25 ≤ U m n J β false)
    (hk : k ≤ across n) :
    ∃ x : Site n, k ≤ R x ∧ linearCost m (β*J) / (k+1:ℝ) < equalCorr m (β*J) 0 x := by
  by_contra! h
  let A := shellCost m (β*J)
  have ha := shell_pos m (β*J)
  let B := linearCost m (β*J) / (k+1:ℝ)
  have hb : 0 ≤ B := div_nonneg (linear_pos ..).le (by positivity)
  have hs : A * (k+1:ℝ) * B ≤ 1/64 := by unfold A B linearCost; field_simp; norm_num
  rcases hk.eq_or_lt with he|hl
  · subst k
    have ht : (side n:ℝ) ≤ 4*((across n:ℝ)+1) := by
      exact_mod_cast (by unfold across side; omega : side n ≤ 4*(across n+1))
    have hw : β*J*timeCost m (β*J) * side n * B ≤
        shellCost m (β*J) * (4*((across n:ℝ)+1)) * B := by
      gcongr
      exact shell_current_ge ..
    unfold A at hs
    linarith only [far_floor hc hu hb h,hs,hw]
  obtain ⟨j,hj,hja,hL⟩ := crosses hl
  obtain ⟨M,hM,hf,he⟩ := iterate_far hc hb (show Far m n (β*J) k B from h) hs hj
  have hF : Far m n (β*J) (across n) M := fun x hx => hf x (hja.trans hx)
  have ht : (side n:ℝ) ≤ 4*((j:ℝ)+1)*(k+1:ℝ) := by exact_mod_cast hL
  have hw : β*J*timeCost m (β*J) * side n * M ≤
      shellCost m (β*J) * (4*((j:ℝ)+1)*(k+1:ℝ)) * M := by
    gcongr
    exact shell_current_ge ..
  linarith only [far_floor hc hu hM hF,he,hw]

end Half
