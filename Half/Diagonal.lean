module

public import Half.Lay
public import Half.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Inverse-linear lower bounds in every direction via two covers and a fixed-site mirror. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n : ℕ} {c b : ℝ}

theorem four_cost (hc : 0 ≤ c) (n : ℕ) :
    Real.exp (-c * Real.pi^2) * part 0 n c ^ 4 ≤ part 0 (twice n) c := by
  have h₁ := ratio_cost hc n n
  have h₂ := ratio_cost hc n (twice n)
  have hs := side_pos n
  rw [mul_div_cancel_right₀ _ hs.ne'] at h₁
  rw [side_twice,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,mul_div_cancel_right₀ _ hs.ne'] at h₂
  have h := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le h₁ 2) h₂
    (Real.exp_pos _).le (sq_nonneg _)
  rw [← square_total,← square_total]
  change Real.exp _ * netZ 0 c (gridNet n n) (neutral _) ^ 4 ≤ netZ 0 c _ (neutral _)
  rw [← freeZ_eq,← freeZ_eq]
  have hp := freeZ_pos 0 c n n
  have hp' := freeZ_pos 0 c (twice n) n
  rw [ratio,ratio,freeZ_swap 0 c n (twice n),sq (Real.exp _),← Real.exp_add,← Real.exp_add,
    show -c*(Real.pi/2)^2 + -c*(Real.pi/2)^2 + -c*((Real.pi/2)^2*2) =
      -c*Real.pi^2 by ring] at h
  field_simp at h
  simpa only [neg_mul] using h

theorem through_slant (hc : 0 ≤ c) (a k : ℕ) (ha : 0 < a) (hk : 0 < k)
    (hs : a+k ≤ side n) :
    equalCorr 0 c 0 (pointX (twice n) (a+k)) * part 0 (twice n) c ≤
      totalZ c (slant n) * (part 0 n c * (equalCorr 0 c 0 ((a:Coord n),(k:Coord n)) * part 0 n c)) := by
  let z : Mid n := (((↑(a+k:ℕ)),↑k),decide (a+k = side n))
  let w : Mid n := ((↑k,0),false)
  let v : Mid n := (diagonalFold n).r w
  have hz : (diagonalFold n).inside z := (before a k ha hk hs).1
  have hw : (diagonalFold n).inside w := (before a k ha hk hs).2
  have h₁ := cover_num (grid_noloop n n) hc crossing z w
  change numerator c (slant n) z w ≤ _ at h₁
  rw [square_total,square_num,equal_difference,show w.1 - z.1 = -((a:Coord n),(k:Coord n)) by
    ext <;> simp [w,z],equal_neg] at h₁
  have h₂ : numerator c (slant n) z v ≤ _ := (diagonalFold n).compare (diagonal_valid n) hc hz hw
  have hg : NoLoop (slant n) := cover_loopless (grid_noloop n n) crossing
  have h₃ := cover_num hg hc upperCut (z,false) (v,false)
  have hz' : laySites n (z,false) = (↑(a+k:ℕ),(k:Coord (twice n))) := lay_top _ _ ha hs
  have hv' : laySites n (v,false) = (0,(k:Coord (twice n))) := by
    change (glue (0:Coord n) false,glue (k:Coord n) false) = _
    simp [glue,ZMod.val_natCast_of_lt (by omega : k < side n)]
  rw [(lay_match n).num c,hz',hv',square_num,equal_difference,
    show ((0,(k:Coord (twice n))) - (↑(a+k:ℕ),(k:Coord (twice n)))) =
      -pointX (twice n) (a+k) by simp [pointX],equal_neg] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_left (h₂.trans h₁) (total_pos hg c).le)


theorem slant_le (hc : 0 ≤ c) (n : ℕ) : totalZ c (slant n) ≤ part 0 n c ^ 2 := by
  rw [← square_total]
  exact cover_upper (grid_noloop n n) hc 0 crossing

theorem diagonal_compare (hc : 0 ≤ c) (a k : ℕ) (ha : 0 < a) (hk : 0 < k)
    (hs : a+k ≤ side n) :
    Real.exp (-c * Real.pi^2) * equalCorr 0 c 0 (pointX (twice n) (a+k)) ≤
      equalCorr 0 c 0 ((a:Coord n),(k:Coord n)) := by
  have hp := part_pos 0 n c
  have hq := equal_nn hc 0 (0:Site n) ((a:Coord n),(k:Coord n))
  have hr := equal_nn hc 0 (0:Site (twice n)) (pointX (twice n) (a+k))
  apply le_of_mul_le_mul_right _ (pow_pos hp 4)
  have h := (mul_le_mul_of_nonneg_left (four_cost hc n) hr).trans (through_slant hc a k ha hk hs)
  have ht := mul_le_mul_of_nonneg_right (slant_le hc n)
    (mul_nonneg hp.le (mul_nonneg hq hp.le))
  linarith only [h,ht]

def linearFloor (b : ℝ) :=
  Real.exp (-(b*(1/2))*Real.pi^2) * axcoef (b*(1/2)) / 2

theorem linearFloor_pos (hb : 0 < b) : 0 < linearFloor b :=
  div_pos (mul_pos (Real.exp_pos _) (axcoef_pos (by positivity))) (by norm_num)

theorem natural_bound (hb : 0 < b) (h : μ b = 0) (a k : ℕ)
    (ha : 2*a ≤ side n) (hk : 2*k ≤ side n) :
    (2 * linearFloor b) / ((a+k:ℕ)+1:ℝ) ≤
      equalCorr 0 (b*(1/2)) 0 ((a:Coord n),(k:Coord n)) := by
  let c := b*(1/2)
  have hc : 0 < c := by unfold c; positivity
  have hu (p : ℕ) : 2/25 ≤ U 0 p (1/2) b false :=
    le_trans (by norm_num : (2:ℝ)/25 ≤ 91/1000) (all_test hb h p false).le
  have hs : a+k ≤ side n := by omega
  have hl (p d : ℕ) (hd : 2*d ≤ side p) :
      2 * linearFloor b / (d+1:ℝ) ≤ equalCorr 0 c 0 (pointX p d) := by
    refine le_trans ?_ (axis_linear (by norm_num) hb (hu p) hd)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he := Real.exp_le_one_iff.mpr (show -c * Real.pi^2 ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    unfold linearFloor
    unfold c at *
    linarith only [mul_le_of_le_one_left (axcoef_pos (by positivity : 0 < b*(1/2))).le he]
  by_cases h0 : a = 0
  · subst a
    rw [equal_swap]
    simpa [pointX,c] using hl n k hk
  by_cases h1 : k = 0
  · subst k
    simpa [pointX,c] using hl n a ha
  refine le_trans ?_ (diagonal_compare hc.le a k (by omega) (by omega) hs)
  have h₂ := axis_linear (by norm_num : 0 < (1:ℝ)/2) hb (hu (twice n))
    (by rw [side_twice]; omega : 2*(a+k) ≤ side (twice n))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-c * Real.pi^2)).le)
  unfold linearFloor c
  ring

theorem linear_lower (hb : 0 < b) (h : μ b = 0) (x : Site n) :
    linearFloor b / ((graphDist x:ℝ)+1) ≤ green b x := by
  have he : equalCorr 0 (b*(1/2)) 0 x = 2 * green b x := G_equal ..
  rcases x with ⟨u,v⟩
  rw [coord_rad,equal_swap,Prod.swap_prod_mk,coord_rad,equal_swap,Prod.swap_prod_mk] at he
  have hl := natural_bound hb h _ _ (rad_size u) (rad_size v)
  rw [he,mul_div_assoc] at hl
  change linearFloor b / ((↑(rad u+rad v:ℕ):ℝ)+1) ≤ _
  linarith only [hl]

end Half
