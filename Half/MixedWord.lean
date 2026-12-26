module

public import Half.CoreBand
public import Half.WordBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Finite rectangles with arbitrarily many different non-overlapping insertions. -/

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


def leak (r : ℝ) (p a m : ℕ) := 32*r*side p/↑(a*m:ℕ)

theorem charge_leak (hr : 0 ≤ r) (p n p' : ℕ) (h : side p' = 4 * side n) :
    rent r n p ≤ 32*r*side p / side p' := by
  refine (rent_le hr _ _).trans_eq ?_
  rw [h,Nat.cast_mul,Nat.cast_ofNat]
  have ht : 0 < (side n:ℝ) := side_pos _
  field_simp
  ring

theorem rental (hr : 0 ≤ r) (p n p' : ℕ) (h : side p' = 4 * side n)
    (u v : ℕ) (e : u*v = side n) (c : ℝ) :
    ((bulk (2*r) p ^ u)^2 * Real.exp c * bulk (2*r) p ^ u)^v * freeZ 0 (2*r) n p ≤
      Real.exp (v*c + 32*r*side p/side p') * freeZ 0 (2*r) p' p := by
  have hp : 0 ≤ 2*r := by positivity
  have hb := bulk_pos hp p
  refine (mul_le_mul_of_nonneg_left (Cylinder.price hp n p) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (Real.exp_le_exp.mpr (add_le_add le_rfl
    (charge_leak hr p n p' h))) (Cylinder.floor hp p' p) (by positivity) (Real.exp_pos _).le)
  rw [Real.exp_add,Real.exp_nat_mul,h,pow_mul,← e]
  unfold rent
  rw [← e]
  simp only [mul_pow,← pow_mul]
  rw [show u * 2 * v = 2 * (u*v) by ring,pow_mul,mul_comm 4, pow_mul]
  exact le_of_eq (by ring)

def bands (h : w = 2*q) (e : s = w*2) (b : m = s*t')
    (f : ZMod t' → Panel a U w l → ℝ) :=
  fabric b fun i z => f i (center h e z)

theorem mixed_word (h : w = 2*q) (e : s = w*2) (b : m = s*t') (d : t' = 2*j) (u : Bool)
    (f : ZMod t' → Panel a U w l → ℝ) (C : ZMod t' → ℝ)
    (hc : ∀ i, (kit hr g w U).costs (f i) (C i)) :
    (law hr g m u U).Cost (bands h e b f) ((∑ i, C i) + leak r p a m) := by
  apply word_cost hr g b d u
  intro i
  let n := dim a (q*(2*j))
  have he : side n = a*q*(2*j) := by unfold n; rw [dim_side hr.ge,mul_assoc]
  have hn : side (dim a m) = 4*side n := by rw [dim_side hr.ge,he,b,d,e,h]; ring
  have ht := (kit_blank (U:=U) hr g h).shorter (hc i) (padded_limit hr g h e (f i) j)
    (sleeve_limit hr.nn p a q _ he)
  refine ht.trans ((rental hr.nn p n (dim a m) hn _ _ he.symm (C i)).trans_eq ?_)
  rw [dim_side hr.ge m,← d]
  rfl

end Sheet
end Half
