module

public import Half.Mix
public import QXY.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A logarithmic potential with an inner plateau about any vertex of a square torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


variable {k a : ℕ}

theorem harmonic_strict : StrictMono harmonicSum := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [harmonic_succ]
  exact lt_add_of_pos_right _ (by positivity)

def plateau (z : Site n) (a k : ℕ) (u : ℝ) (x : Site n) :=
  u * harmonicSum k - max (u * harmonicSum a) (shellField k u (x-z))

def offset (z : Site n) : Bond n ≃ Bond n :=
  (Equiv.subRight z).prodCongr (Equiv.refl _)

theorem local_step (z : Site n) (a k : ℕ) (u : ℝ) (e : Bond n) :
    |slope (gridNet n n) (plateau z a k u) e| ≤
    |gradient (shellField k u) (offset z e,false)| := by
  have he : rectTip e - z = tip (offset z e) := by
    rcases e with ⟨⟨x,y⟩,b⟩
    cases b <;> ext <;> simp [tip,step,rectTip,offset] <;> abel
  have hm (v x y : ℝ) : |v - max (u*harmonicSum a) x - (v - max (u*harmonicSum a) y)| ≤
      |x-y| := by
    rw [abs_le]
    have h := abs_le.mp (le_refl |x-y|)
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  simp only [slope,gridNet,plateau,he,gradient,src,dst,Bool.false_eq_true,ite_true,ite_false]
  apply hm

theorem local_energy (z : Site n) (a k : ℕ) (u : ℝ) :
    ∑ e, slope (gridNet n n) (plateau z a k u) e ^ 2 ≤ 8*u^2 * harmonicSum k := by
  refine le_trans ?_ (shell_energy n k u)
  rw [energy,Fintype.sum_prod_type (f := fun a : Arc n => gradient (shellField k u) a ^ 2)]
  rw [← Equiv.sum_comp (offset z) (fun e => ∑ i, gradient (shellField k u) (e,i)^2)]
  refine sum_le_sum fun e _ => ?_
  rw [Fintype.sum_bool]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact sq_le_sq.mpr (local_step z a k u e)

def within (z : Site n) (a : ℕ) (φ : Edge n n → ℝ) : Prop :=
  ∀ e, φ e ≠ 0 → ∀ b, R (gridNet n n e b - z) ≤ a
def outside (z : Site n) (k : ℕ) (φ : Edge n n → ℝ) : Prop :=
  ∀ e, φ e ≠ 0 → ∀ b, k ≤ R (gridNet n n e b - z)

def fee (c : ℝ) (a : ℕ) := 4 * Real.exp (16*c + 4 * exponent 0 1 c * harmonicSum a)

theorem island (hc : 0 ≤ c) (hk : a < k) {φ ψ : Edge n n → ℝ}
    {z : Site n} (hφ : within z a φ) (hψ : outside z k ψ) (hsize : toll φ + toll ψ ≤ 16) :
    |ch c (gridNet n n) (φ+ψ) - ch c (gridNet n n) φ * ch c (gridNet n n) ψ| ≤
    fee c a * (k:ℝ) ^ (-exponent 0 1 c) := by
  let u := 4 * exponent 0 1 c
  have he := exponent_pos zero_le_one hc 0
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := by unfold u exponent; field_simp; nlinarith [mul_nonneg hc (sq_nonneg (cap 0))]
  have ht : 0 < u * harmonicSum k - u * harmonicSum a :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (harmonic_strict hk) hu)
  have h₁ : reaches (gridNet n n) φ (plateau z a k u) (u*harmonicSum k-u*harmonicSum a) := by
    intro e h b
    rw [plateau,shellField,max_eq_left]
    exact mul_le_mul_of_nonneg_left (harmonic_strict.monotone ((min_le_right ..).trans
      (hφ e h b))) hu.le
  have h₂ : reaches (gridNet n n) ψ (plateau z a k u) 0 := by
    intro e h b
    rw [plateau,shellField,min_eq_left (hψ e h b),max_eq_right (sub_pos.mp ht).le,sub_self]
  have hf := fun e => (local_step z a k u e).trans (shell_bound k hu.le hu' _)
  refine (cluster hc (grid_noloop _ _) ht h₁ h₂ hf).trans ?_
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [fee,Real.rpow_def_of_pos hk',mul_assoc 4 (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hd : 8 * c * u ≤ 1 / 2 := by
    simpa only [show cap 0 = 1 by norm_num [cap,spin],one_pow,mul_one] using
      exponent_cost zero_le_one hc 0
  have h₃ := mul_le_mul_of_nonneg_right hd (mul_nonneg hu.le (harmonic_nonneg k))
  have h₄ := mul_le_mul_of_nonneg_right
    ((Real.log_le_log hk' (show (k:ℝ) ≤ 1+k by linarith)).trans (harmonic_log k)) he.le
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add hsize (local_energy z a k u)) hc
  unfold u at *
  linarith only [h₃,h₄,h₅]


end Mix
end Half
