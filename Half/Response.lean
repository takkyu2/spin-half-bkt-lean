module

public import Half.Kit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Real Taylor coefficients from domination of the limiting repeated strip traces. -/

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


def W (K : Kit J Ω) (s : ℝ) (k : ℕ) (f : Ω → ℝ) := s⁻¹ • K.op k f
def first (K : Kit J Ω) (s : ℝ) (k : ℕ) (f : Ω → ℝ) := K.W s k f
def second (K : Kit J Ω) (s : ℝ) (k : ℕ) (f : Ω → ℝ) := K.W s k (fun i => f i^2/2)
def signal (K : Kit J Ω) (s : ℝ) (k : ℕ) (f : Ω → ℝ) (x : ℝ) :=
  K.W s k (fun i => Real.exp (x*f i))

theorem Odd.profile (ho : K.Odd f) (h : K.Slow (fun i => both (f i)) 100)
    (hs : K.radius < s) :
    ∀ᶠ k in atTop, Profile (K.W s k 1) (K.first s k f) (K.second s k f) := by
  have h₁ := h.dominate (g := f) (by norm_num) (fun i => linear (f i))
  have h₂ := h.dominate (g := fun i => f i^2/2) (by norm_num) (fun i => quadratic (f i))
  have h₀ : K.Slow 1 1 := by rw [Slow,mul_one]; exact K.short
  filter_upwards [h₀.normal hs zero_lt_one,h₁.normal hs (by norm_num),
    h₂.normal hs (by norm_num)] with k ht hl hq
  have hp := K.pos.trans hs
  refine ⟨(K.start k).scale (by positivity),ht,?_,?_,hl,hq⟩
  · have he : (K.op k f)ᵀ = K.op k (-f) := ho k id
    rw [first,W,transpose_smul,he,map_neg,smul_neg]
  have he := ho k (fun x => x^2/2)
  simp only [Function.comp_def,neg_sq] at he
  rw [second,W,transpose_smul,he]

theorem taylor (h : K.Slow (fun i => both (f i)) 100) (hs : K.radius < s)
    (hx : 0 < x) (hx' : x ≤ 1/2) :
    ∀ᶠ k in atTop, Taylor (K.signal s k f x) (K.W s k 1) (K.first s k f) (K.second s k f) x := by
  have ht : K.Slow (fun i => gap x (f i)) (10000*x^3) := by
    refine ((h.smul (t := 100*x^3) (by positivity)).dominate (by positivity)
      (g := fun i => gap x (f i)) (fun i => remainder hx.le hx' (f i))).mono ?_
    exact le_of_eq (by ring)
  have he : (fun i => gap x (f i)) = (fun i => Real.exp (x*f i)) -
      (1 + x • f + x^2 • (fun i => f i^2/2)) := by
    funext i; simp [gap]; ring
  filter_upwards [ht.normal hs (by positivity)] with k hk
  rw [he,map_sub,map_add,map_add,map_smul,map_smul,smul_sub,smul_add,smul_add,
    smul_comm s⁻¹ x,smul_comm s⁻¹ (x^2)] at hk
  exact hk

theorem Odd.short (ho : K.Odd f) (hu : K.costs f c)
    (hc : c ≤ 2) (hx : 0 < x) (hs : Small x) :
    K.costs (x • f) (10^10*x^2) := by
  apply below_of_scaled K.pos (Real.exp_pos _)
  intro s he
  have h := both_estimate hu ho hc
  filter_upwards [ho.profile h he,taylor h he hx (le_trans hs (by norm_num))] with k hk ht
  exact hk.first ht hx hs

end Kit
end Form
end Half
