module

public import Half.MomentTest
public import Half.NoFee
public import Half.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A finite-alphabet strip with a positive limiting family of repeated traces. -/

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


structure Kit (J : ℕ → Type) [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] (Ω : Type) where
  op : ∀ k, (Ω → ℝ) →ₗ[ℝ] Mat (J k) ℝ
  radius : ℝ
  pos : 0 < radius
  start : ∀ k, Polar.Square (op k 1)
  short : Below (fun k => op k 1) radius
  samples : (Ω → ℝ) → ℕ → ℝ
  limit : ∀ g, Sample (fun k => op k g) (samples g)
  dom : ∀ g f, (∀ i, |g i| ≤ f i) → ∀ n, n ≠ 0 → samples g n ≤ samples f n

namespace Kit

variable (K : Kit J Ω)

def Slow (f : Ω → ℝ) (c : ℝ) :=
  Below (fun k => K.op k f) (K.radius*c)

def costs (f : Ω → ℝ) (c : ℝ) := K.Slow (fun i => Real.exp (f i)) (Real.exp c)

def Odd (f : Ω → ℝ) := ∀ k (g : ℝ → ℝ), (K.op k (g ∘ f))ᵀ = K.op k (fun i => g (-f i))

variable {K}

theorem Slow.mono (h : K.Slow f c) (he : c ≤ d) : K.Slow f d :=
  Below.mono h (mul_le_mul_of_nonneg_left he K.pos.le)

theorem Slow.dominate (h : K.Slow f c) (hc : 0 < c) (he : ∀ i, |g i| ≤ f i) :
    K.Slow g c :=
  compare (mul_pos K.pos hc) (K.limit g) (K.limit f) (K.dom _ _ he) h

theorem Slow.smul (h : K.Slow f c) (ht : 0 < t) : K.Slow (t • f) (t*c) := by
  unfold Slow
  simp only [map_smul,mul_left_comm K.radius t]
  exact Below.smul h ht

theorem Slow.normal (h : K.Slow f c) (he : K.radius < s) (hc : 0 < c) :
    ∀ᶠ k in atTop, Bdd (s⁻¹ • K.op k f) c :=
  Below.normal h he (K.pos.trans he) hc

theorem costs.mono (h : K.costs f c) (he : c ≤ d) : K.costs f d :=
  Slow.mono h (Real.exp_le_exp.mpr he)

theorem costs.zero (K : Kit J Ω) : K.costs (fun _ => 0) 0 := by
  simp only [costs,Slow,Real.exp_zero,mul_one]
  exact K.short

theorem Odd.neg (h : K.Odd f) (hu : K.costs f c) : K.costs (-f) c := by
  have he := Below.tr hu
  simp only [costs,Slow,Pi.neg_apply]
  have ht (k) : (K.op k (fun i => Real.exp (f i)))ᵀ =
      K.op k (fun i => Real.exp (-f i)) := h k Real.exp
  simpa only [ht] using! he

theorem both_estimate (hu : K.costs f c) (ho : K.Odd f)
    (hc : c ≤ 2) : K.Slow (fun i => both (f i)) 100 := by
  have he := Below.plus hu (ho.neg hu)
  have h₁ : Real.exp c ≤ 9 := by
    have hx : Real.exp 1 ≤ 3 := by
      have hy := Real.abs_exp_sub_one_sub_id_le (x := 1) (by simp)
      linarith [(abs_le.mp hy).2]
    refine (Real.exp_le_exp.mpr hc).trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have ht : K.Slow ((fun i => Real.exp (f i)) + (fun i => Real.exp (-f i))) 100 := by
    unfold Slow
    simp only [map_add]
    refine he.mono ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) K.pos.le
  exact ht

end Kit

end Form
end Half
