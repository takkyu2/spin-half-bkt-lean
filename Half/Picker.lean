module

public import Half.Comb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sparse cut fields. Their squared norm and exponential moments are computed on the original torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Cut

variable {l m b g d h i j : ℕ}


def teeth (n b h : ℕ) : Finset (Coord n) := (range h).image fun i => ↑(b+2*i:ℕ)

def picker (n b h : ℕ) (t : Coord p → ℝ) (e : Edge n p) : ℝ :=
  if e.2 then 0 else if e.1.1 ∈ teeth n b h then t e.1.2 else 0

theorem teeth_inj (hb : b+2*h ≤ side n) :
    Set.InjOn (fun i => (↑(b+2*i:ℕ):Coord n)) ↑(range h) := by
  intro x hx y hy he
  simp only [mem_coe,mem_range] at hx hy
  have hv := congrArg ZMod.val he
  simp only [ZMod.val_natCast_of_lt (show b+2*x < side n by omega),
    ZMod.val_natCast_of_lt (show b+2*y < side n by omega)] at hv
  omega

theorem picker_cost (hb : b+2*h ≤ side n) (t : Coord p → ℝ) :
    ∑ e, picker n b h t e ^ 2 = h * ∑ y, t y ^ 2 := by
  have he : (teeth n b h).card = h := by rw [teeth,card_image_of_injOn (teeth_inj hb),card_range]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,picker,ite_true,Bool.false_eq_true,ite_false,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,ite_pow]
  rw [sum_comm]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,he,nsmul_eq_mul,Finset.mul_sum]

theorem picker_le {t : Coord p → ℝ} (ht : ∀ y, |t y| ≤ 1) (n b h : ℕ) (e : Edge n p) :
    |picker n b h t e| ≤ 1 := by
  unfold picker
  split_ifs <;> first | exact ht _ | norm_num

theorem picker_read (hb : b+2*h ≤ side n) (t : Coord p → ℝ) (a : Web n p k) :
    linear (picker n b h t) a = ∑ y, t y * sample b h a y := by
  simp only [linear,Fintype.sum_prod_type,Fintype.sum_bool,picker,ite_true,Bool.false_eq_true,
    ite_false,zero_mul,zero_add,ite_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,teeth,sum_image (teeth_inj hb),
    sample,Finset.mul_sum]
  rfl

theorem charged_size (hc : 0 ≤ c) (hn : side n = 4*h) (k : ℕ) (t : Coord p → ℝ) :
    size2 (charged k c h t) =
    total c n p k (fun a => Real.exp (linear (picker n 0 (2*h) t) a)) := by
  rw [size2,(charged_symm ..).eq,← charged_add,charged,
    show 2*(h+h) = side n by omega,trace_pin hc]
  refine sum_congr rfl fun a _ => ?_
  have he : tape a = clip 0 (2*(h+h)) (tape a) := by
    rw [clip,List.drop_zero,List.take_of_length_le (by simp only [tape,List.length_ofFn]; omega)]
  change weight c a * payout (h+h) t (tape a) = _
  dsimp only
  rw [payout,picker_read (show 0+2*(2*h) ≤ side n by omega)]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  rw [he,read_clip (by omega),← two_mul]

end Cut


end Clock
end Half
