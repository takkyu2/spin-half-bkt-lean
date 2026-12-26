module

public import Half.Cost
public import QXY.Interpolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Controlling partition ratios when comparing arbitrary periods to one even period. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n l p s t : ℕ} {c r : ℝ}

def areaCost (c : ℝ) := Real.exp (c*((Real.pi/2)^2*4))

theorem area_ge (hc : 0 ≤ c) : 1 ≤ areaCost c :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem area_pos (c : ℝ) : 0 < areaCost c := Real.exp_pos _

theorem double_charge (hc : 0 ≤ c) (h : side p ≤ 4*side s) :
    freeZ 0 c s p ^ 2 ≤ areaCost c * freeZ 0 c (twice s) p := by
  have h₁ := ratio_cost hc s p
  have hs := side_pos s
  have h₂ : (areaCost c)⁻¹ ≤ ratio 0 c s p := by
    refine le_trans ?_ h₁
    rw [areaCost,← Real.exp_neg,Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [mul_div_assoc]
    gcongr
    exact (div_le_iff₀ hs).mpr (by exact_mod_cast h)
  rw [ratio,← one_div,div_le_div_iff₀ (area_pos _) (pow_pos (freeZ_pos ..) _),
    one_mul,mul_comm] at h₂
  exact h₂

theorem iter_charge (hc : 0 ≤ c) (h : side p ≤ 4*side s)
    (he : freeZ 0 c s p = r ^ side s) :
    r ^ side (twice (twice (twice s))) ≤
      areaCost c ^ 7 * freeZ 0 c (twice (twice (twice s))) p := by
  have h₁ := double_charge (p := p) hc h
  have h₂ := double_charge (p := p) (s := twice s) hc (by rw [side_twice]; omega)
  have h₃ := double_charge (p := p) (s := twice (twice s)) hc (by rw [side_twice,side_twice]; omega)
  have ha := area_pos c
  have h₄ : (freeZ 0 c s p ^ 2)^2 ≤ areaCost c^3 * freeZ 0 c (twice (twice s)) p := by
    refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
    rw [mul_pow,pow_succ (areaCost c) 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
  have hz := freeZ_pos 0 c (twice (twice (twice s))) p
  rw [side_twice,side_twice,side_twice,
    show 2*(2*(2*side s)) = ((side s*2)*2)*2 by ring,
    pow_mul,pow_mul,pow_mul,← he]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₄ 2).trans ?_
  rw [mul_pow,← pow_mul,pow_succ (areaCost c) 6,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

theorem contract_power {r z K : ℝ} {a d : ℕ} (hr : 0 < r) (hz : 0 < z)
    (hk : 1 ≤ K) (had : a ≤ d) (hd : r^d ≤ K*z^d) : r^a ≤ K*z^a := by
  rcases le_total r z with h|h
  · exact (pow_le_pow_left₀ hr.le h _).trans (le_mul_of_one_le_left (by positivity) hk)
  apply le_of_mul_le_mul_right _ (pow_pos hz (d-a))
  rw [mul_assoc K,← pow_add,Nat.add_sub_of_le had]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le h _) (pow_pos hr a).le).trans
    (by rwa [← pow_add,Nat.add_sub_of_le had])

theorem lower_ratio (hc : 0 ≤ c) (h : side p ≤ 4*side s) (hn : side n ≤ 4*side s)
    (hr : 0 < r) (he : freeZ 0 c s p = r ^ side s) :
    r ^ (2 * side n) ≤ areaCost c ^ 7 * freeZ 0 c n p ^ 2 := by
  obtain ⟨z,hz,he'⟩ := free_root 0 (twice n) p c
  have ha := area_pos c
  have hw : side (twice n) ≤ side (twice (twice (twice s))) := by
    simp only [side_twice]
    omega
  have hu := box_upper hc (by rw [side_twice]; exact even_two_mul _) hw hz he' 0
  have ht := contract_power hr hz (one_le_pow₀ (area_ge hc) (n := 7)) hw
    ((iter_charge hc h he).trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  rw [← he',side_twice] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (double_upper hc ..) (by positivity))

theorem strip_ratio (hc : 0 ≤ c) (h : side p ≤ 4*side s)
    (hs : Even (side s)) (hm : side s ≤ side n) (hn : side n ≤ 4*side s)
    (ht : side s + side t = 2*side n) :
    freeZ 0 c s p * freeZ 0 c t p ≤ areaCost c ^ 7 * freeZ 0 c n p ^ 2 := by
  obtain ⟨r,hr,he⟩ := free_root 0 s p c
  have hl := lower_ratio hc h hn hr he
  rw [he]
  have hu : freeZ 0 c t p ≤ r^side t := box_upper hc hs (by omega) hr he 0
  exact (mul_le_mul_of_nonneg_left hu (pow_pos hr _).le).trans (by rwa [← pow_add,ht])

end Half
