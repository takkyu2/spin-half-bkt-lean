module

public import Half.TestPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Upper bounds uniform at sufficiently fine clock mesh. -/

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


def Below (F : ∀ k, Mat (J k) ℝ) (c : ℝ) :=
  ∀ d, c < d → ∀ᶠ k in atTop, Bdd (F k) d

section
omit [∀ k, DecidableEq (J k)]

theorem Below.mono (h : Below F c) (he : c ≤ d) : Below F d :=
  fun _ e => h _ (he.trans_lt e)

theorem Below.tr (h : Below F c) : Below (fun k => (F k)ᵀ) c := by
  intro d hd
  filter_upwards [h _ hd] with k hk using hk.tr

theorem Below.plus (h : Below F c) (g : Below G d) :
    Below (fun k => F k + G k) (c+d) := by
  intro s hs
  let e := (s-(c+d))/2
  filter_upwards [h (c+e) (by unfold e; linarith),g (d+e) (by unfold e; linarith)]
    with k hk gk
  exact (hk.plus gk).mono (by unfold e; linarith)

theorem Below.smul (h : Below F c) (ht : 0 < t) :
    Below (fun k => t • F k) (t*c) := by
  intro d hd
  filter_upwards [h (d/t) ((lt_div_iff₀' ht).mpr hd)] with k hk
  simpa only [mul_div_cancel₀ _ ht.ne'] using! hk.scaled ht.le

theorem Below.normal (h : Below F (r*c)) (hr : r < s) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ k in atTop, Bdd (s⁻¹ • F k) c := by
  filter_upwards [h (s*c) (by gcongr)] with k hk
  simpa only [inv_mul_cancel_left₀ hs.ne'] using! hk.scaled (inv_pos.mpr hs).le

theorem below_of_scaled (hr : 0 < r) (hc : 0 < c)
    (h : ∀ s, r < s → ∀ᶠ k in atTop, Bdd (s⁻¹ • F k) c) :
    Below F (r*c) := by
  intro d hd
  have hs := (lt_div_iff₀ hc).mpr hd
  have hp := hr.trans hs
  filter_upwards [h _ hs] with k hk
  simpa only [smul_inv_smul₀ hp.ne',div_mul_cancel₀ _ hc.ne'] using! hk.scaled hp.le

end

theorem moment_nn (A : Mat I ℝ) (n : ℕ) : 0 ≤ moment A n := by
  rw [moment,(leftFrame A).tr]
  exact sum_nonneg fun i _ => pow_nonneg ((leftFrame A).positive (left A) i) _

theorem Below.higher (h : Below F c) (hc : 0 < c)
    (h₁ : Tendsto (fun k => moment (F k) m) atTop (𝓝 x))
    (h₂ : Tendsto (fun k => moment (F k) (n+m)) atTop (𝓝 y)) :
    y ≤ (c^2)^n * x := by
  have he : ∀ᶠ d in 𝓝[>] c, y ≤ (d^2)^n * x := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    have ht : c < d := hd
    apply le_of_tendsto_of_tendsto h₂ (h₁.const_mul _)
    filter_upwards [h _ ht] with k hk using hk.higher (hc.trans ht) n m
  have hh : Continuous fun d : ℝ => (d^2)^n * x := by fun_prop
  exact ge_of_tendsto (hh.continuousWithinAt (s := Set.Ioi c) (x := c)).tendsto he

theorem below_of_trace (hc : 0 < c)
    (h : ∀ d, c < d → ∃ n : ℕ, n ≠ 0 ∧ ∃ x, x < (d^2)^n ∧
     Tendsto (fun k => moment (F k) n) atTop (𝓝 x)) : Below F c := by
  intro d hd
  obtain ⟨n,hn,_,hx,he⟩ := h d hd
  filter_upwards [he.eventually (gt_mem_nhds hx)] with k hk using
    sufficient (hc.trans hd) hn (le_of_lt hk)

end Form
end Half
