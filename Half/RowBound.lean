module

public import Half.SplitRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Cost of a family of disjoint reflected intervals in the vertical direction. -/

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


open Clock (size2)

def rent (r : ℝ) (n p : ℕ) := Cylinder.tax (2*r) p / side n

def ceiling (r : ℝ) (n p : ℕ) (d : ℝ) :=
  Real.exp (d + rent r n p) * bulk (2*r) p ^ side n

theorem to_ceiling {Ω : Type} [Fintype Ω] {p₀ : Mass Ω} {f : Ω → ℝ} (hr : 0 ≤ r)
    (h : p₀.Cost f d) (n p : ℕ) :
    p₀.sumExp f * freeZ 0 (2*r) n p ≤ ceiling r n p d := by
  rw [ceiling,Real.exp_add,mul_assoc]
  exact mul_le_mul h (Cylinder.price (show 0 ≤ 2*r by positivity) n p) (freeZ_pos ..).le (Real.exp_pos _).le

theorem of_ceiling {Ω : Type} [Fintype Ω] {p₀ : Mass Ω} {f : Ω → ℝ}
    (hr : 0 ≤ r) (n p : ℕ) (h :
    (p₀.sumExp f * freeZ 0 (2*r) n p)^2 ≤
    Real.exp (2*d) * bulk (2*r) p ^ (side n * 2)) : p₀.Cost f d := by
  rw [two_mul d,Real.exp_add,← sq,pow_mul,← mul_pow] at h
  have hb := bulk_pos (show 0 ≤ 2*r by positivity) p
  apply le_of_mul_le_mul_right _ (freeZ_pos 0 (2*r) n p)
  exact (le_of_sq_le_sq h (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Cylinder.floor (by positivity) ..) (Real.exp_pos _).le)

theorem twin_limit (σ : Equiv.Perm U) (f : Panel a U m l → ℝ) :
    Tendsto (fun k => size2 (tested (dim a m) k r f)) atTop
      (𝓝 ((prob hr m (l*2) U).sumExp (twin σ f) *
        freeZ 0 (2*r) (dim a (l*2)) (dim a m))) := by
  simpa only [twin_op,Clock.size2] using! tested_limit hr (twin σ f)

theorem stack_cost (h : l = q*j) (hj : 2 ≤ j) (σ : Equiv.Perm U)
    (f : ZMod j → Panel a U m q → ℝ) (C : ZMod j → ℝ)
    (hc : ∀ i, (prob hr m (q*2) U).Cost (twin σ (f i)) (C i))
    (hd : (∑ i, C i) + j * rent r (dim a (q*2)) (dim a m) ≤ 2*d) :
    (prob hr m l U).Cost (stack h f) d := by
  have hh := hr.nn
  have hp : 0 ≤ 2*r := by positivity
  apply of_ceiling hh (dim a l) (dim a m)
  have hu := tendsto_finsetProd (s := univ) (fun i _ => twin_limit hr σ (f i))
  refine (le_of_tendsto_of_tendsto' ((tested_limit hr (stack h f)).pow 2) hu
    (fun k => ?_)).trans ?_
  · simp only [stack_op]
    exact hs hj _
  refine (prod_le_prod₀ (fun i _ => mul_nonneg (Mass.sumExp_nn ..) (freeZ_pos ..).le)
    (fun i _ => to_ceiling hh (hc i) _ _)).trans ?_
  rw [show (∏ i, ceiling r (dim a (q*2)) (dim a m) (C i)) =
      Real.exp ((∑ i, C i) + j * rent r (dim a (q*2)) (dim a m)) *
      bulk (2*r) (dim a m) ^ (side (dim a l)*2) by
    simp only [ceiling,prod_mul_distrib,← Real.exp_sum,sum_add_distrib,sum_const,card_univ,
      ZMod.card,nsmul_eq_mul,prod_const,← pow_mul,dim_side hr.ge]
    rw [h]
    ring_nf]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (pow_pos (bulk_pos hp _) _).le

end Sheet
end Half
