module

public import Half.HalfData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reflection across two parallel mirrors and strict decrease of the tie-breaking cost. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


variable {f : Fold X} {g : Net E X}

omit [Fintype X] [DecidableEq X] in
theorem mirrored_sum (h : f.Valid g) {D : Type} [AddCommMonoid D]
    (A : X → X → D) (ha : ∀ x y, A y x = A x y) :
    ∑ e, A (f.r (g e false)) (f.r (g e true)) = ∑ e, A (g e false) (g e true) := by
  obtain ⟨u,hu⟩ := h.1
  change ∑ e, A (f.reflection (g e false)) (f.reflection (g e true)) = _
  refine Fintype.sum_equiv u _ _ fun e => ?_
  rcases hu e with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hx,hy]
  rw [hx,hy,ha]

def volume (g : Net E X) (v : Data X) := ∑ e, levy v (g e false) (g e true)
def wired (g : Net E X) (v : Data X) := ∑ e, term v (g e false) (g e true)
def score (g : Net E X) (r : ℝ) (v : Data X) := (exp (r • wired g v)).trace

omit [Fintype E] in
theorem adjustment (h : f.Valid g) (hc : Complete f) (v : Data X) (e : E) :
    relation f v (g e false) (g e true) := by
  have hh := h.2 e
  exact relate hc ⟨hh.2,hh.1⟩ _

theorem joint_score (h : f.Valid g) (hc : Complete f) (v : Data X) (hr : 0 ≤ r) :
    2 * score g r v ≤ score g r (tape f v false) + score g r (tape f v true) := by
  have ht := Bridge.sum (fun e => (adjustment h hc v e).1)
  have hu (w : Data X) : (r/2) • (∑ e, (roll f (term w (g e false) (g e true)) +
      roll f (term w (f.r (g e false)) (f.r (g e true))))) = roll f (r • wired g w) := by
    rw [sum_add_distrib,← map_sum,← map_sum,mirrored_sum h _ (term_swap w),
      ← two_smul ℝ,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),map_smul]
    rfl
  have hk := ht.scale (show 0 ≤ r/2 by positivity)
  rw [hu,hu,hu] at hk
  exact compare f hk

omit [Fintype X] [DecidableEq X] in
theorem finite_source {v : Data X} {S : Set ℝ} (h : ∀ x y, v x y ∈ S) (h₀ : 0 ∈ S)
    (f : Fold X) (b : Bool) (x y : X) : tape f v b x y ∈ S := by
  unfold tape
  split_ifs <;> first | exact h₀ | exact h _ _

theorem volume_decreases (h : f.Valid g) (hc : Complete f) (v : Data X)
    (e : E) (he : Split f (g e false) (g e true)) (hv : diff v (g e false) (g e true) ≠ 0) :
    volume g (tape f v false) + volume g (tape f v true) < 2 * volume g v := by
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => (adjustment h hc v i).2)
  let L (i : E) := if Split f (g i false) (g i true)
    then 4 * levy v (g i false) (g i true) else 0
  have hp : 0 < ∑ i, L i := by
    apply sum_pos' (fun i _ => ?_) ⟨e,mem_univ e,?_⟩
    · unfold L; rw [ite_eq_left he,levy]
      positivity
    · unfold L levy; split <;> positivity
  have hs (w : Data X) : ∑ i, (levy w (g i false) (g i true) +
      levy w (f.r (g i false)) (f.r (g i true))) = 2 * volume g w := by
    rw [sum_add_distrib,mirrored_sum h _ (levy_swap w),two_mul]; rfl
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,hs,hs,hs] at hh
  unfold L at hp
  linarith only [hh,hp]

end Polar
end Half
