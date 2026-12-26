module

public import Half.Coverage
public import Half.ReadoutSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Calibration of the diagonal filter for small measured amplitudes. -/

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


def strengthAt (r : ℝ) := r/10^20
def rate (r : ℝ) := r/10^24
def slopeAt (r : ℝ) (n : ℕ) := strengthAt r * (8 * (1/(n:ℝ)^2))
def damp (r : ℝ) (m : X → Bool) (J : U → G n ↪ X) (i : State X) :=
  -strengthAt r * totalSq m J i

def surface (g : Net E X) (r : ℝ) (J : U → G n ↪ X) (e : E) :=
  slopeAt r n * (coverSum J (g e false) + coverSum J (g e true))

variable {g : Net E X}

omit [NeZero n] in
theorem slope_small (hr : 0 < r) (hn : Sized r n) : slopeAt r n * 2 ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by linarith [hn.2.2]
  have hx : (1:ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero (by
    intro he; rw [he,Nat.cast_zero] at hn'; exact lt_irrefl _ hn') : 0 < n)
  unfold slopeAt strengthAt
  field_simp
  nlinarith [hn.2.2]

omit [Fintype E] in
theorem Exclusive.lips (h : Exclusive J) (hr : 0 < r) (hn : Sized r n)
    (M : X → Bool) (g : Net E X) : Lips g (damp r M J) (surface g r J) := by
  constructor
  · intro e
    have hp : 0 ≤ slopeAt r n := by unfold slopeAt strengthAt; positivity
    apply le_trans _ (slope_small hr hn)
    exact mul_le_mul_of_nonneg_left (by linarith [h.coverSum (g e false),h.coverSum (g e true)]) hp
  intro e i j hij
  rw [damp,damp,← mul_sub,abs_mul,abs_neg,abs_of_nonneg
    (show 0 ≤ strengthAt r by unfold strengthAt; positivity),surface,slopeAt,mul_assoc]
  exact mul_le_mul_of_nonneg_left (move_total M J hij) (by unfold strengthAt; positivity)

theorem screen_price (h : Exclusive J) (hg : Four g) (r : ℝ) :
    price (surface g r J) ≤ 16 * slopeAt r n ^2 * (Fintype.card U * (n:ℝ)^2) := by
  have hh (e : E) : surface g r J e ^2 ≤ slopeAt r n ^2 * 2 *
      (coverSum J (g e false) + coverSum J (g e true)) := by
    rw [surface,mul_pow,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hx := add_nonneg (covered J (g e false)) (covered J (g e true))
    nlinarith [add_le_add (h.coverSum (g e false)) (h.coverSum (g e true))]
  have he := sum_le_sum (s := univ) fun e _ => hh e
  rw [← Finset.mul_sum,hg.deg,cover_mass] at he
  unfold price
  linarith only [he]

theorem small_fee (h : Exclusive J) (hg : Four g) (hr : 0 < r) (hn : Sized r n) :
    r * price (surface g r J) + rate r * Fintype.card U ≤ Fintype.card U * ((n:ℝ)^2/r) := by
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (screen_price h hg r) hr.le) _).trans ?_
  have he : r * (16*slopeAt r n^2*n^2) + rate r ≤ (n:ℝ)^2/r := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have hh := pow_le_pow_left₀ hr.le hn.2.2.le 4
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hn.2.2.le 2) (sq_nonneg (n:ℝ))
    unfold rate slopeAt strengthAt
    field_simp
    linarith only [hh,hx,pow_nonneg hn'.le 4]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card U))]

end Polar
end Half
