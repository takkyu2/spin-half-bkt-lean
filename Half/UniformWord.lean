module

public import Half.MixedWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Summing the small singular values and retaining the true untwisted denominator. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}

variable {s t' : ℕ} [NeZero s] [NeZero t']


theorem discard (j : ℕ) (h : c ≤ j/4) : (3/4:ℝ)^j * Real.exp c ≤ 1 := by
  have ht : (3/4:ℝ) ≤ Real.exp (-1/4) := by linarith [Real.add_one_le_exp (-1/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht j)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  linarith

theorem tail_le (hr : 0 ≤ r) (p n n' u j : ℕ) (h : side n = u*(2*j))
    (h' : side n' = u*(16*j)) (hc : rent r n p ≤ j/4) :
    (3/4:ℝ)^j * ((bulk (2*r) p ^ u)^(14*j) * freeZ 0 (2*r) n p) ≤ freeZ 0 (2*r) n' p := by
  have hp : 0 ≤ 2*r := by positivity
  have hb := bulk_pos hp p
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Cylinder.price hp n p) (by positivity)) (by positivity)) ?_
  apply le_trans _ (Cylinder.floor hp n' p)
  rw [mul_left_comm ((bulk (2*r) p ^ u)^(14*j)) (Real.exp _),← pow_mul,← pow_add,← mul_assoc,
    show u*(14*j) + side n = side n' by rw [h,h']; ring]
  exact mul_le_of_le_one_left (by positivity) (discard j hc)

theorem forty (j : ℕ) (x z : ℝ) (hz : 0 ≤ z) :
    40 * Real.exp (10^11*x^2)^(4*j) * z + z ≤
    Real.exp ((↑(4*j:ℕ):ℝ)*(10^11*x^2)+40) * z := by
  rw [Real.exp_add,Real.exp_nat_mul]
  have hu := one_le_pow₀ (Real.one_le_exp_iff.mpr
    (show (0:ℝ) ≤ 10^11*x^2 by positivity)) (n := 4*j)
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ hz
  nlinarith [Real.add_one_le_exp 40]

variable {x : ℝ}

theorem full_word (h : w = 2*q) (e : s = w*2) (b : m = s*(4*j))
    (u : Bool) (f : Panel a U w l → ℝ)
    (hc : (kit hr g w U).costs f 2) (ho : (kit hr g w U).Odd f)
    (hx : 0 < x) (hs : x ≤ 1/10^6) (ht : rent r (dim a (q*(2*j))) p ≤ j/4) :
    (law hr g m u U).Cost (bands h e b (fun _ => x • f))
      ((↑(4*j:ℕ):ℝ)*(10^11*x^2)+40) := by
  let n := dim a (q*(2*j))
  have hn : side n = a*q*(2*j) := by unfold n; rw [dim_side hr.ge,mul_assoc]
  have hm : side (dim a m) = a*q*(16*j) := by rw [dim_side hr.ge,b,e,h]; ring
  rw [show (↑(4*j:ℕ):ℝ)*(10^11*x^2) = ∑ _ : ZMod (4*j), 10^11*x^2 by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]]
  apply word_cost hr g b (show 4*j = 2*(2*j) by ring) u
  intro i
  have hh := (kit_blank (U:=U) hr g h).full hc ho hx hs
    (padded_limit hr g h e (x • f) (2*j)) (sleeve_limit hr.nn p a q _ hn)
    (sleeve_limit hr.nn p a q _ hm)
  exact hh.trans ((add_le_add le_rfl (tail_le hr.nn p n (dim a m) (a*q) j hn hm ht)).trans
    (forty j x _ (freeZ_pos ..).le))

end Sheet
end Half
