module

public import Half.Mirror
public import Half.Flips
public import Half.FarLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coordinate monotonicity and the inverse-linear axis bound, with no parity restriction. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n k j p : ℕ} {c : ℝ}

theorem axis_valid (n p : ℕ) : (axisFold n p).Valid (gridNet n p) := by
  refine ⟨flip_match n p,?_⟩
  rintro ⟨⟨x,y⟩,_|_⟩
  · simp only [Fold.Allowed,axisFold,gridNet,rectTip,ite_true,Bool.false_eq_true,
      ite_false,flip_val,Prod.mk.injEq,and_true]
    have hx := x.val_lt
    constructor <;> intro h k <;> apply ZMod.val_injective <;>
      simp only [flip_val,plus_one_val] at * <;> split_ifs at * <;> omega
  simp only [Fold.Allowed,axisFold,gridNet,rectTip,ite_true,Bool.false_eq_true,
    ite_false,flip_val]
  have hx := x.val_lt
  constructor <;> intro h k <;> exfalso <;> omega

theorem prev_equal (hc : 0 ≤ c) (hj : 2*(j+1) ≤ side n) (y : Coord n) :
    equalCorr 0 c 0 ((↑(j+1:ℕ):Coord n),y) ≤ equalCorr 0 c 0 ((↑j:Coord n),y) := by
  let z : Site n := ((j:Coord n),y)
  have hz : (axisFold n n).inside z := by
    change 2 * (j : Coord n).val + 1 < side n
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have h0 : (axisFold n n).inside 0 := by simp [axisFold,side]
  have h := (axisFold n n).compare (axis_valid ..) hc hz h0
  rw [square_num,square_num,equal_difference 0 c z,equal_difference 0 c z,zero_sub,
      equal_neg,show (axisFold n n).r 0 - z = -((↑(j+1:ℕ):Coord n),y) by
        ext <;> simp [axisFold,flipX,z]; abel,equal_neg] at h
  exact le_of_mul_le_mul_right h (part_pos ..)

theorem coord_decr (hc : 0 ≤ c) (h : k ≤ j) (hj : 2*j ≤ side n) (y : Coord n) :
    equalCorr 0 c 0 ((j:Coord n),y) ≤ equalCorr 0 c 0 ((k:Coord n),y) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (prev_equal hc hj _).trans (ih (by omega))

theorem coord_rad (c : ℝ) (x y : Coord n) :
    equalCorr 0 c 0 (x,y) = equalCorr 0 c 0 ((rad x:Coord n),y) := by
  rcases rad_repr x with h|h
  · exact congrArg (fun z => equalCorr 0 c 0 (z,y)) h
  rw [← equal_neg]
  rw [Prod.neg_mk,show -x = (rad x:Coord n) from neg_eq_iff_eq_neg.mpr h]
  exact (equal_reflect ..).symm

theorem larger_axis (hc : 0 ≤ c) (x y : Coord n) (hx : k ≤ rad x) :
    equalCorr 0 c 0 (x,y) ≤ equalCorr 0 c 0 (pointX n k) := by
  rw [coord_rad c x y]
  refine (coord_decr hc hx (rad_size x) y).trans ?_
  rw [equal_swap,pointX,equal_swap 0 c ((k:Coord n),0)]
  simp only [Prod.swap_prod_mk]
  rw [coord_rad c y]
  simpa only [Nat.cast_zero] using coord_decr hc (Nat.zero_le _) (rad_size y) (k:Coord n)

theorem radius_axis (hc : 0 ≤ c) (x : Site n) (hx : k ≤ R x) :
    equalCorr 0 c 0 x ≤ equalCorr 0 c 0 (pointX n k) := by
  rcases le_max_iff.mp hx with h|h
  · exact larger_axis hc _ _ h
  rw [equal_swap]
  exact larger_axis hc _ _ h


def axcoef (c : ℝ) := linearCost 0 c * localFloor 0 c / linkCost 0

theorem axcoef_pos (hc : 0 < c) : 0 < axcoef c :=
  div_pos (mul_pos (linear_pos ..) (localFloor_pos hc _)) (link_pos _)

theorem axis_linear {J β : ℝ} (hJ : 0 < J) (hβ : 0 < β)
    (hu : 2/25 ≤ U 0 n J β false) (hk : 2*k ≤ side n) :
    axcoef (β*J) / (k+1:ℝ) ≤ equalCorr 0 (β*J) 0 (pointX n k) := by
  have hc := mul_pos hβ hJ
  let d := min k (across n)
  have hd : k ≤ d+2 := by unfold d across; omega
  have he : d ≤ k := min_le_left ..
  obtain ⟨x,hx,h⟩ := far_linear hc.le hu (min_le_right k (across n))
  have hl := (h.le.trans (radius_axis hc.le x hx))
  have hp := linear_pos 0 (β*J)
  have hh : linearCost 0 (β*J) / (k+1:ℝ) ≤ equalCorr 0 (β*J) 0 (pointX n d) :=
    le_trans (div_le_div_of_nonneg_left hp.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right he 1)) hl
  have ht := link_equal hc.le (by positivity) (localFloor_pos hc _).le hh
    (two_apart hc 0 n d k (by omega) hd)
  exact le_trans (by unfold axcoef; exact le_of_eq (by ring)) ht

end Half
