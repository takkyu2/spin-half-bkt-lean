module

public import Half.Offset
public import Half.BlockRelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A one-component block dipole and its exact realization as a source field. -/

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

variable {P : Mesh U} {M₀ : X → Bool}


def jointSource (h : Layout T P J) (m : X → Bool) (c b : Bool) (q : U → ℝ) (r : ℝ) (e : X × Bool) :=
  (relay h b q e + offsetField h m c (divg (P b) q) e)/r

theorem together_id (h : Layout T P J) (hm : ∀ u, Balanced M₀ (J u)) (c b : Bool) (q : U → ℝ)
    (hr : 0 < r) :
    test (liftWeights h M₀ c (divg (P b) q)) =
      fun i => r * drive (links T) (jointSource h M₀ c b q r) i := by
  funext i
  have he : drive (links T) (jointSource h M₀ c b q r) i =
      (drive (links T) (relay h b q) i +
        drive (links T) (offsetField h M₀ c (divg (P b) q)) i) / r := by
    simp only [drive,jointSource,div_mul_eq_mul_div,add_mul,← Finset.sum_div,sum_add_distrib]
  rw [he,mul_div_cancel₀ _ hr.ne',relay_id,offset_id h hm,lift_test,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
theorem together_price (h : Layout T P J) (m : X → Bool) (c b : Bool) (q : U → ℝ) (r : ℝ) :
    cost (jointSource h m c b q r) ≤ 9 / r^2 * ∑ u, q u^2 := by
  let w := divg (P b) q
  have he := sum_le_sum (s := univ) fun e _ =>
    square_add (relay h b q e) (offsetField h m c w e)
  rw [← Finset.mul_sum,sum_add_distrib] at he
  have hh : (∑ e, (relay h b q e + offsetField h m c w e)^2) ≤ 18 * ∑ u, q u ^2 := by
    have hw : ∑ u, w u^2 ≤ 4 * ∑ u, q u^2 := diff_price _ _
    linarith only [he,hw,offset_price (M₀ := m) h c w,relay_price h b q,
      show 0 ≤ ∑ u, q u ^2 by positivity]
  simp only [cost,jointSource,div_pow,← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh (sq_nonneg r))
    (by norm_num : (0:ℝ)≤2)).trans (le_of_eq ?_)
  ring

omit [DecidableEq X] in
theorem coord_norm (h : Layout T P J) (m : X → Bool) (c : Bool) (w : U → ℝ) :
    ∑ x, liftWeights h m c w x ^2 ≤ 1/(n:ℝ)^2 * ∑ u, w u^2 := by
  rw [h.sum,Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  have hn := NeZero.pos n
  simp only [liftWeights,h.copy_here,mul_pow,← Finset.mul_sum]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (sum_le_sum (fun y _ => (show select m (J u) c y ^2 ≤ unitMass n y ^2 by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (select_size m (J u) c y) 2))).trans ?_
  simp only [unitMass,sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow]
  exact le_of_eq (by field_simp)

omit [DecidableEq X] in
theorem tax_cost {g : Net E X} (h : Four g) (v : X → ℝ) :
    price (tax g v) ≤ 64 * ∑ x, v x^2 := by
  have he (e : E) : tax g v e ^2 ≤ 8 * (v (g e false)^2 + v (g e true)^2) := by
    rw [tax,mul_pow]
    have ha := square_add |v (g e false)| |v (g e true)|
    rw [sq_abs,sq_abs] at ha
    linarith
  have ht := sum_le_sum (s := univ) fun e _ => he e
  rw [← Finset.mul_sum,h.deg (fun x => v x^2)] at ht
  unfold price
  linarith

end Polar
end Half
