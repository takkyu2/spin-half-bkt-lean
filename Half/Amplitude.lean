module

public import Half.Calibration
public import Half.Ascend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-temperature lower bound on the true block magnetizations of the selected cells. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


theorem Family.dyadic (hh : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (h : n = a*m) (l : ℕ) (hm : m = 2^l)
    (hbase : (Fintype.card (U × G m):ℝ) / 125 ≤ orderSq (refineBy h J) ρ) :
    Fintype.card U * reserve r a n ≤ orderSq J ρ := by
  subst m
  exact hh.ascend l h hd hbase

theorem Family.amplitude (hh : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (hr : 2^3500 ≤ r) (hn : Sized r n) : Fintype.card U / 150 ≤ orderSq J ρ := by
  obtain ⟨⟨t,ht⟩,hu,_⟩ := hn
  have hm : n = seed * (2^depth*2^t) := by rw [← mul_assoc,← width_factor,ht]
  have hj := hh.refine ht
  have hp : Pack T (refineBy ht J) cutoff r strength D := by
    refine ⟨hh.regular,hh.gauss,calibration hr,fun z => (hj.squares z).patch,hj.disjoint,
      hj.fee.trans ?_⟩
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hh.rp).mpr (width_bound hr))
  have ha := hp.initial hd width_factor smoothing
  rw [order_comp ht width_factor hm] at ha
  have hx : (Fintype.card (U × G (2^depth*2^t)):ℝ) / 125 ≤ orderSq (refineBy hm J) ρ := by
    convert ha using 1
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
    ring
  have hz := hh.dyadic hd hm (depth+t) (pow_add 2 depth t).symm hx
  have hn' : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  linarith only [hz,mul_le_mul_of_nonneg_left (reserve_bound hh.rp seed_large hn' hu)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card U))]

omit [NeZero n] in
theorem Sized.even (h : Sized r n) : Even n := by
  obtain ⟨t,ht⟩ := h.1
  rw [ht]
  exact (show Even width by unfold width; exact even_two.pow_of_ne_zero (by decide)).mul_right _

omit [NeZero n] in
theorem Sized.ge (h : Sized r n) : width ≤ n := by
  obtain ⟨t,ht⟩ := h.1
  rw [ht]
  exact Nat.le_mul_of_pos_right _ (by positivity)

end Polar
end Half
