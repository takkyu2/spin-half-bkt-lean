module

public import Half.SpotStrip
public import Half.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summable control across adjacent scales gives the full limit of two-edge probes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Mix

namespace Spot

variable {q r : Spot} {l m d a s u : ℕ}


def size (q r : Spot) := q.x+q.y+r.x+r.y+1

def cost (q r : Spot) (c : ℝ) := areaCost c ^ 7 * fee c (size q r)

theorem price (hc : 0 ≤ c) (q r : Spot) {j d : ℕ} (hd : 2^j ≤ d) :
    areaCost c ^ 7 * (fee c (size q r) * (d:ℝ) ^ (-exponent 0 1 c)) ≤
      ((cost q r c + 1) * stepRatio c ^ j)^2 := by
  have hk : 0 < cost q r c := by unfold cost fee; have := area_pos c; positivity
  have he := Real.rpow_le_rpow_of_nonpos
    (by positivity : (0 : ℝ) < ↑(2^j:ℕ)) (by exact_mod_cast hd : (↑(2^j:ℕ):ℝ) ≤ d)
    (neg_nonpos.mpr (exponent_pos zero_le_one hc 0).le)
  have h₂ : (↑(2^j:ℕ):ℝ) ^ (-exponent 0 1 c) = (stepRatio c ^ j)^4 := by
    rw [stepRatio,Nat.cast_pow,Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← pow_mul,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    congr 1
    ring
  rw [h₂] at he
  rw [← mul_assoc,mul_pow]
  apply mul_le_mul (show cost q r c ≤ (cost q r c + 1)^2 by nlinarith) _ (by positivity) (sq_nonneg _)
  exact he.trans (pow_le_pow_of_le_one (pow_pos (step_range hc).1 _).le
    (pow_le_one₀ (step_range hc).1.le (step_range hc).2.le) (by decide))

theorem compare (hc : 0 ≤ c) {j : ℕ} (hj : size q r ≤ j)
    (hm : side (refSide j) ≤ side n) (hn : side n ≤ 4*side (refSide j)) :
    dist (sense q r n n c) (sense q r (refSide j) (refSide j) c) ≤
      (2*(cost q r c+1)) * stepRatio c ^ j := by
  let d := 2^j * 2^j
  have hd : 2^j ≤ d := Nat.le_mul_of_pos_right _ (by positivity)
  have hs : side (refSide j) = 4*d := by
    rw [refSide,size_sample (by positivity),mul_assoc]
  have h₀ : size q r < d := (hj.trans_lt Nat.lt_two_pow_self).trans_le hd
  have hx : 0 < cost q r c := by unfold cost fee; have := area_pos c; positivity
  have hq := (step_range hc).1
  have he {u v : Spot} {p : ℕ} (hu : near d (size q r) (slide d u))
      (hv : near d (size q r) (slide d v)) (hp : side (refSide j) ≤ side p)
      (hp' : side p ≤ 4*side (refSide j)) :
      dist (sense u v n p c) (sense u v (refSide j) p c) ≤
        (cost q r c + 1) * stepRatio c ^ j := by
    have h := (strip hc hu hv h₀ hs hp hm hn hp').trans (price hc q r hd)
    rw [slide_eq,slide_eq] at h
    rw [Real.dist_eq]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by rw [sq_abs]; exact h)
  have h₁ := he (u:=q) (v:=r) (by unfold near size slide; dsimp; omega)
    (by unfold near size slide; dsimp; omega) hm hn
  have h₂ := he (u:=q.turn) (v:=r.turn) (by simp only [near,size,slide,turn]; omega)
    (by simp only [near,size,slide,turn]; omega) le_rfl (by omega)
  rw [turn_eq,turn_eq] at h₂
  exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem limit (hc : 0 ≤ c) (q r : Spot) :
    ∃ x, Tendsto (fun n => sense q r n n c) atTop (𝓝 x) := by
  let A := 2*(cost q r c+1)
  have h := step_range hc
  have hh : CauchySeq (fun j => sense q r (refSide j) (refSide j) c) := by
    apply cauchySeq_of_summable_dist
    apply Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one h.1.le h.2).mul_left A)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (size q r)] with j hj
    rw [Real.norm_of_nonneg dist_nonneg,dist_comm]
    exact compare hc hj (by rw [next_ref]; omega) (next_ref j).le
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hh
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one h.1.le h.2).const_mul A).comp scale_tends
  rw [mul_zero] at ht
  refine ⟨x,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [scale_tends.eventually (eventually_ge_atTop (size q r)),
    ht.eventually_lt_const (half_pos he),
    Metric.tendsto_nhds.mp (hx.comp scale_tends) _ (half_pos he)] with m h₀ h₁ h₂
  obtain ⟨ha,hb⟩ := scale_interval m
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add ((compare hc h₀ ha hb).trans_lt h₁)
    h₂).trans_eq (add_halves _))

end Spot


end Clock
end Half
