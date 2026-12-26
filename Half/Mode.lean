module

public import Half.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The static transverse response, as a sum of two actual thermal curvatures. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

def mode (c : ℝ) (n p : ℕ) (u : Coord n → ℝ) :=
  response c (field p (fun x => Real.cos (u x))) +
  response c (field p (fun x => Real.sin (u x)))

def amp (u : Coord n → ℝ) (a : Web n p k) :=
  run (fun x => Real.cos (u x)) a ^ 2 + run (fun x => Real.sin (u x)) a ^ 2

def wave (q : ℝ) (x : Coord n) := q * x.val
def stair (q : ℝ) (x : Coord n) := q * ((2 * (x.val / 2) : ℕ) : ℝ)

def transverse (c : ℝ) (n : ℕ) (q : ℝ) := mode c n n (wave q)
def first (n : ℕ) := 2*Real.pi / side n

theorem first_pos (n : ℕ) : 0 < first n := div_pos (by positivity) (side_pos n)

theorem amp_limit (hc : 0 ≤ c) (u : Coord n → ℝ) (p : ℕ) :
    Tendsto (fun k => avg c n p k (fun a => amp u a)) atTop (𝓝 (mode c n p u)) := by
  simpa only [amp,avg_add,mode] using (run_second hc (fun x => Real.cos (u x)) p).add
    (run_second hc (fun x => Real.sin (u x)) p)

theorem mode_nonneg (hc : 0 ≤ c) (u : Coord n → ℝ) (p : ℕ) : 0 ≤ mode c n p u :=
  add_nonneg (response_nn hc _) (response_nn hc _)

theorem mode_bound (hc : 0 ≤ c) (u : Coord n → ℝ) : mode c n n u ≤ c := by
  refine (add_le_add (run_bound hc _ _) (run_bound hc _ _)).trans ?_
  rw [← mul_add,← add_div,← sum_add_distrib]
  simp only [Real.cos_sq_add_sin_sq,sum_const,nsmul_eq_mul,mul_one,card_univ,Coord,ZMod.card,
    div_self (side_pos n).ne']
  exact le_rfl

theorem mode_zero (hc : 0 ≤ c) (n : ℕ) (i : Bool) : transverse c n 0 = U 0 n 1 c i := by
  have h := amp_limit hc (wave (n := n) 0) n
  simp only [amp,run,wave,zero_mul,Real.cos_zero,Real.sin_zero,one_mul,sum_const_zero,
    show (0:ℝ)^2 = 0 by norm_num,add_zero] at h
  exact tendsto_nhds_unique h (wind_limit hc n i)

theorem young {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    y ^ 2 ≤ (1+t) * x^2 + (1+1/t) * (y-x)^2 := by
  have hh : 1 + 1/t = (t+1)/t := by field_simp
  rw [hh,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith only [sq_nonneg ((1+t)*x-y)]

theorem response_young (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (f g : Coord n → ℝ) :
    response c (field n g) ≤ (1+t) * response c (field n f) +
      (1+1/t) * response c (field n (g-f)) := by
  apply le_of_tendsto_of_tendsto (run_second hc g n)
    (((run_second hc f n).const_mul (1+t)).add ((run_second hc (g-f) n).const_mul (1+1/t)))
  apply Eventually.of_forall
  intro k
  dsimp only
  rw [← avg_mul,← avg_mul,← avg_add]
  apply mono hc
  intro a
  have h : run (g-f) a = run g a - run f a := by simp [run,sub_mul,sum_sub_distrib]
  rw [h]
  exact young ht _ _

theorem stair_cost {q : ℝ} (hq : 0 ≤ q) (x : Coord n) :
    (Real.cos (stair q x) - Real.cos (wave q x))^2 +
    (Real.sin (stair q x) - Real.sin (wave q x))^2 ≤ q^2 := by
  have h₁ : 0 ≤ wave q x - stair q x := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ hq
    exact_mod_cast (show 2*(x.val/2) ≤ x.val by omega)
  have h₂ : wave q x - stair q x ≤ q := by
    have h : (x.val:ℝ) ≤ ((2*(x.val/2):ℕ):ℝ) + 1 :=
      by exact_mod_cast (show x.val ≤ 2*(x.val/2)+1 by omega)
    unfold wave stair
    linarith only [mul_le_mul_of_nonneg_left h hq]
  have h₃ := (cost_cos _).trans (pow_le_pow_left₀ h₁ h₂ 2)
  rw [Real.cos_sub] at h₃
  linarith only [h₃,Real.sin_sq_add_cos_sq (wave q x),Real.sin_sq_add_cos_sq (stair q x)]

theorem stair_bound (hc : 0 ≤ c) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    mode c n n (stair q) ≤ transverse c n q + c * (2*q+q^2) := by
  have h := add_le_add
    (response_young hc hq (n := n) (fun x => Real.cos (wave q x)) (fun x => Real.cos (stair q x)))
    (response_young hc hq (n := n) (fun x => Real.sin (wave q x)) (fun x => Real.sin (stair q x)))
  rw [add_add_add_comm,← mul_add,← mul_add] at h
  refine h.trans ?_
  have hb := add_le_add
    (run_bound hc (n := n) ((fun x => Real.cos (stair q x))-(fun x => Real.cos (wave q x))) n)
    (run_bound hc (n := n) ((fun x => Real.sin (stair q x))-(fun x => Real.sin (wave q x))) n)
  rw [← mul_add,← add_div,← sum_add_distrib] at hb
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_le_sum (s := univ) fun x _ => stair_cost hq.le (n := n) x) (side_pos n).le) hc))
        (by positivity))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_div_cancel_left₀ _ (side_pos n).ne']
  have he : (1+1/q) * (c*q^2) = c*(q^2+q) := by field_simp
  rw [he]
  have hq' := mul_le_mul_of_nonneg_left (mode_bound hc (n := n) (wave q)) hq.le
  unfold transverse mode at *
  linarith only [hq']

end Clock
end Half
