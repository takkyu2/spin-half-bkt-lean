module

public import Half.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Pass the padded-strip estimates to the clock limit before making the rectangle large. -/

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


structure Blank (K : Kit J Ω) (F : ∀ k, Mat (J k) ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  radius : K.radius = r^2
  short : Below F r
  symm : ∀ k, (F k).IsSymm
  square : ∀ k, K.op k 1 = F k ^ 2

def padded (K : Kit J Ω) (F : ∀ k, Mat (J k) ℝ) (f : Ω → ℝ) (k : ℕ) :=
  F k * K.op k (fun i => Real.exp (f i)) * F k

variable {u₀ u₁ u₂ : ℝ}

theorem Blank.shorter (h : Blank K F r) (hf : K.costs f c)
    (ha : Tendsto (fun k => moment (K.padded F f k) m) atTop (𝓝 u₀))
    (hb : Tendsto (fun k => (F k ^ (2*m)).trace) atTop (𝓝 u₁)) :
    u₀ ≤ (r^2*Real.exp c*r)^(2*m) * u₁ := by
  have hr := h.pos
  have he : ∀ᶠ s in 𝓝[>] r, u₀ ≤ (s^2 * Real.exp c * s)^(2*m) * u₁ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hh : r < s := hs
    have hp := hr.trans hh
    have ht : K.radius * Real.exp c < s^2 * Real.exp c := by rw [h.radius]; gcongr
    apply le_of_tendsto_of_tendsto ha (hb.const_mul _)
    filter_upwards [h.short _ hh,hf _ ht] with k hk ht
    exact restore_blank ht (by positivity) hk hp (h.symm k) m
  have hc : Continuous (fun s : ℝ => (s^2*Real.exp c*s)^(2*m) * u₁) := by fun_prop
  exact ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi r) (x := r)).tendsto he

theorem Blank.full (h : Blank K F r) (hu : K.costs f 2) (ho : K.Odd f)
    (hx : 0 < x) (hs : Small x)
    (ha : Tendsto (fun k => moment (K.padded F (x • f) k) (2*n)) atTop (𝓝 u₀))
    (hb : Tendsto (fun k => (F k ^ (2*n)).trace) atTop (𝓝 u₁))
    (hc : Tendsto (fun k => (F k ^ (16*n)).trace) atTop (𝓝 u₂)) :
    u₀ ≤ 40 * Real.exp (10^11*x^2)^(4*n) * u₂ + (3/4:ℝ)^n * (r^(14*n) * u₁) := by
  have hr := h.pos
  let c := 40 * Real.exp (10^11*x^2)^(4*n)
  have he : ∀ᶠ s in 𝓝[>] r, u₀ ≤ c * u₂ + (3/4:ℝ)^n * (s^(14*n) * u₁) := by
    filter_upwards [self_mem_nhdsWithin] with s he
    have hh : r < s := he
    have hp := hr.trans hh
    have ht : K.radius < s^2 := by rw [h.radius]; gcongr
    have h₀ := both_estimate hu ho le_rfl
    apply le_of_tendsto_of_tendsto ha ((hc.const_mul _).add ((hb.const_mul _).const_mul _))
    filter_upwards [h.short _ hh,ho.profile h₀ ht,taylor h₀ ht hx (le_trans hs (by norm_num))]
      with k hk hu hv
    have hB : Bdd (s⁻¹ • F k) 1 := by simpa [hp.ne'] using hk.scaled (inv_pos.mpr hp).le
    have hg : K.W (s^2) k 1 = (s⁻¹ • F k)^2 := by rw [W,h.square,smul_pow,inv_pow]
    apply restore hp
    exact Form.padded hu hv hx hs ((h.symm k).smul _) hB hg n
  have hh : Continuous (fun s : ℝ => c * u₂ + (3/4:ℝ)^n * (s^(14*n) * u₁)) := by fun_prop
  exact ge_of_tendsto (hh.continuousWithinAt (s := Set.Ioi r) (x := r)).tendsto he

end Kit
end Form
end Half
