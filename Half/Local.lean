module

public import Half.Approx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local response and covariances for every fixed finite separation and every positive temperature. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


def needle (e : Edge n p) (j : Edge n p) : ℝ := if j = e then 1 else 0

theorem needle_linear (e : Edge n p) (a : Web n p k) : linear (needle e) a = flux (a e) := by
  simp [linear,needle,ite_mul]

theorem needle_sq (e : Edge n p) : ∑ j, needle e j ^ 2 = 1 := by simp [needle,ite_pow]

theorem single_fourth (hc : 0 ≤ c) (e : Edge n p) :
    ∀ᶠ k in atTop, avg c n p k (fun a => (flux (a e):ℝ) ^ 4) ≤ 96 * Real.exp c := by
  have he (f : Edge n p → ℝ) (hf : ∀ j, |f j| ≤ 1) (hs : ∑ j, f j ^ 2 = 1) :
      ∀ᶠ k in atTop, avg c n p k (fun a => Real.exp (linear f a)) < 2 * Real.exp c := by
    have h := tilt_le hc hf
    rw [hs,mul_one] at h
    exact (exp_limit c f).eventually_lt_const
      (h.trans_lt (lt_mul_of_one_lt_left (Real.exp_pos _) (by norm_num)))
  have h₀ (j) : |needle e j| ≤ 1 := by unfold needle; split <;> norm_num
  filter_upwards [he _ h₀ (needle_sq e),he (-needle e) (by simpa using h₀)
    (by simpa using needle_sq e)] with k h₁ h₂
  have h := fourth_control hc (needle e) k
  simp_rw [needle_linear] at h h₁
  linarith only [h,h₁,h₂]

theorem fourth_add (x y : ℝ) : (x+y)^4 ≤ 8*x^4 + 8*y^4 := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]

namespace Spot

theorem moment (hc : 0 ≤ c) (q : Spot) (n : ℕ) :
    ∀ᶠ k in atTop, avg c n n k (fun a => linear (q.test n n) a ^ 4) ≤
      q.t^4 * (96 * Real.exp c) := by
  filter_upwards [single_fourth hc (q.edge n n)] with k h
  simp only [value,mul_pow,avg_mul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem pair_limit (hc : 0 ≤ c) (q r : Spot) :
    ∃ x, Tendsto (fun n => response c (q.test n n + r.test n n)) atTop (𝓝 x) := by
  refine response_limit hc (fun n => q.test n n + r.test n n) ?_ (B := 8*(q.t^4*(96*Real.exp c)) + 8*(r.t^4*(96*Real.exp c))) ?_
  · intro t
    obtain ⟨x,hx⟩ := limit hc { q with t := t*q.t } { r with t := t*r.t }
    refine ⟨1-x,(hx.const_sub 1).congr' (Eventually.of_forall fun n => ?_)⟩
    have he (s : Spot) : ({s with t := t*s.t} : Spot).test n n = t • s.test n n := by
      funext e
      by_cases he : e = ((↑s.x,↑s.y),s.i) <;> simp [test,edge,he]
    rw [sense,he,he,← smul_add,Mix.ch,← freeZ_eq]
    rfl
  intro n
  filter_upwards [moment hc q n,moment hc r n] with k hq hr
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 8)))
  rw [← avg_mul,← avg_mul,← avg_add]
  exact mono hc fun a => by rw [linear_add]; exact fourth_add ..

theorem alone (hc : 0 ≤ c) (q : Spot) :
    ∃ x, Tendsto (fun n => response c (q.test n n)) atTop (𝓝 x) := by
  have he (n) : (Spot.mk 0 0 false 0).test n n = 0 := by funext; simp [test]
  simpa only [he,add_zero] using pair_limit hc q ⟨0,0,false,0⟩

theorem covariance (hc : 0 ≤ c) (q r : Spot) :
    ∃ x, Tendsto (fun n => cov c (q.test n n) (r.test n n)) atTop (𝓝 x) := by
  obtain ⟨_,h₁⟩ := pair_limit hc q r
  obtain ⟨_,h₂⟩ := alone hc q
  obtain ⟨_,h₃⟩ := alone hc r
  exact ⟨_,((h₁.sub h₂).sub h₃).div_const _⟩

end Spot

def gamma (c : ℝ) (n p : ℕ) (x : Coord n) (y : Coord p) :=
  cov c (needle ((0,0),true)) (needle ((x,y),true))

theorem gamma_limit (hc : 0 ≤ c) (x y : ℕ) :
    ∃ r, Tendsto (fun n => gamma c n n x y) atTop (𝓝 r) := by
  have he (n : ℕ) : Spot.test ⟨0,0,true,1⟩ n n = needle ((0,0),true) := by
    funext e; simp [Spot.test,Spot.edge,needle]
  simpa only [he] using! Spot.covariance hc ⟨0,0,true,1⟩ ⟨x,y,true,1⟩

theorem gamma_clock (hc : 0 ≤ c) (x : Coord n) (y : Coord p) :
    Tendsto (fun k => avg c n p k (fun a => (flux (a ((0,0),true)):ℝ) * flux (a ((x,y),true))))
      atTop (𝓝 (gamma c n p x y)) := by
  simpa only [needle_linear,gamma] using mixed hc (needle ((0,0),true)) (needle ((x,y),true))


end Clock
end Half
