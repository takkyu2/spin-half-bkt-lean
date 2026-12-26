module

public import Half.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Volume and oscillation of an arbitrary disjoint collection of block observations. -/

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


def coverSum (J : U → G n ↪ X) (x : X) := ∑ u, inBox (J u) x

omit [Fintype X] in
theorem inside_bit (j : G n ↪ X) (x : X) : inBox j x = 0 ∨ inBox j x = 1 := by
  by_cases hx : ∃ y, j y = x
  · obtain ⟨y,rfl⟩ := hx
    right; exact put_here ..
  push Not at hx
  left; exact put_out _ hx

omit [Fintype X] in
theorem covered (J : U → G n ↪ X) (x : X) : 0 ≤ coverSum J x := by
  apply sum_nonneg
  intro u _
  rcases inside_bit (J u) x with h|h <;> simp [h]

omit [Fintype X] in
theorem Exclusive.coverSum (h : Exclusive J) (x : X) : Polar.coverSum J x ≤ 1 := by
  have hb (u : U) : inBox (J u) x = put (J u) (fun _ => 1) x ^2 := by
    change inBox (J u) x = inBox (J u) x ^2
    rcases inside_bit (J u) x with hh|hh <;> rw [hh] <;> norm_num
  simp only [Polar.coverSum,hb]
  exact (h.single (fun _ _ => 1) x (L := 1) (by simp)).trans (by norm_num)

theorem cover_mass (J : U → G n ↪ X) :
    ∑ x, coverSum J x = Fintype.card U * (n:ℝ)^2 := by
  have he (u : U) : ∑ x, inBox (J u) x = (n:ℝ)^2 := by
    have hx := put_sum (J u) (fun _ => 1) (fun _ => 1)
    simpa only [inBox,mul_one,sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow] using hx
  unfold coverSum
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

omit [Fintype X] in
theorem coord_price (m : X → Bool) (j : G n ↪ X) (b : Bool) (x : X) :
    |coords m j b x| ≤ 1/(n:ℝ)^2 * inBox j x := by
  by_cases hx : ∃ y, j y = x
  · obtain ⟨y,rfl⟩ := hx
    rw [coords,inBox,put_here,put_here,mul_one]
    exact select_size ..
  push Not at hx
  simp [coords,inBox,put_out _ hx]

variable {x y : X} {i i' : State X}

theorem move_length (m : X → Bool) (j : G n ↪ X) (h : Move x y i i') :
    |lengthSq m j i - lengthSq m j i'| ≤ 8 * (1/(n:ℝ)^2) * (inBox j x + inBox j y) := by
  have he (b : Bool) :
      |component m j b i ^2 - component m j b i' ^2| ≤
      4 * (1/(n:ℝ)^2) * (inBox j x + inBox j y) := by
    have ha := (abs_add_le ..).trans (add_le_add (component_bound m j b i) (component_bound m j b i'))
    rw [sq_sub_sq,abs_mul]
    apply (mul_le_mul ha (test_change (coords m j b) h) (abs_nonneg _) (by norm_num)).trans
    linarith only [coord_price m j b x,coord_price m j b y]
  rw [lengthSq,lengthSq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Fintype.sum_bool]
  linarith only [he true,he false]

theorem move_total (m : X → Bool) (J : U → G n ↪ X) (h : Move x y i i') :
    |totalSq m J i - totalSq m J i'| ≤ 8 * (1/(n:ℝ)^2) * (coverSum J x + coverSum J y) := by
  simp only [totalSq,coverSum,← sum_sub_distrib,← sum_add_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => move_length m (J u) h)

end Polar
end Half
