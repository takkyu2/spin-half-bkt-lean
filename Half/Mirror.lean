module

public import Half.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! A two-point mirror inequality even when a reflection fixes vertices. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {g : Net E X} {c : ℝ}

namespace Fold
variable (f : Fold X) {x y : X}

def Allowed (x y : X) := (f.inside x → f.inside (f.r y) → f.r x = y) ∧
  (f.inside y → f.inside (f.r x) → f.r y = x)

def Valid (g : Net E X) := Match f.reflection g g ∧ ∀ a, f.Allowed (g a true) (g a false)

theorem good_pair (h : f.Allowed x y) :
    f.Pos ((1+bond x y) + (1+bond (f.r x) (f.r y))) := by
  rw [add_add_add_comm]
  have ht := (Pos.one f).add (Pos.one f)
  rcases f.either x with hx|hx|hx
  · rcases f.either y with hy|hy|hy
    · exact ht.add (f.bond_pos hx hy)
    · rw [← h.1 hx hy,f.inv,bond_swap (f.r x),add_add_add_comm]
      exact (f.crossed hx).add (f.crossed hx)
    rw [bond_swap x,bond_swap (f.r x)]
    exact ht.add (f.fixed_bond hy _)
  · rcases f.either y with hy|hy|hy
    · rw [← h.2 hy hx,f.inv,bond_swap (f.r y),add_add_add_comm]
      exact (f.crossed hy).add (f.crossed hy)
    · have he := f.bond_pos hx hy
      rw [f.inv,f.inv,add_comm] at he
      exact ht.add he
    rw [bond_swap x,bond_swap (f.r x)]
    exact ht.add (f.fixed_bond hy _)
  exact ht.add (f.fixed_bond hx _)

theorem pos_combine (T U : E → SpinMat 0 X) (hc : 0 ≤ c)
    (h : ∀ a, f.Pos ((1+T a) + (1+U a))) (hs : ∑ a, U a = ∑ a, T a) :
    f.Pos ((c:ℂ) • ∑ a, T a + ((c * Fintype.card E : ℝ) : ℂ) • (1:SpinMat 0 X)) := by
  have hp := Pos.sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hs,← two_smul ℂ,sum_const,card_univ] at hp
  have hr : RealNN ((c:ℂ)/2) := ⟨c/2,by positivity,by simp⟩
  have ht := Pos.smul hr hp
  rw [smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),smul_add,add_comm,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul] at ht
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  exact ht

theorem refl_sum (h : f.Valid g) :
    ∑ a, bond (f.r (g a true)) (f.r (g a false)) = ∑ a, bond (g a true) (g a false) := by
  exact bond_sum (e := f.reflection) (g := g) (h := g) h.1

theorem energy_pos (h : f.Valid g) (hc : 0 ≤ c) :
    f.Pos (energy c g + ((c * Fintype.card E : ℝ) : ℂ) • (1:SpinMat 0 X)) := by
  rw [energy_eq]
  exact f.pos_combine (fun a => bond (g a true) (g a false))
    (fun a => bond (f.r (g a true)) (f.r (g a false))) hc
    (fun a => f.good_pair (h.2 a)) (f.refl_sum h)

theorem heat_pos (h : f.Valid g) (hc : 0 ≤ c) (A : SpinMat 0 X) (ha : f.Pos A) :
    0 ≤ (exp (energy c g) * A).trace.re := by
  have ht := ((f.energy_pos h hc).expPos.mul ha).tr
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_c,Matrix.mul_smul,mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,
    ← Complex.ofReal_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ht
  exact nonneg_of_mul_nonneg_right ht (Real.exp_pos _)

theorem compare (h : f.Valid g) (hc : 0 ≤ c) (hx : f.inside x) (hy : f.inside y) :
    numerator c g x (f.r y) ≤ numerator c g x y := by
  have hp := (f.delta_pair hx hy true).add (f.delta_pair hx hy false)
  have he : f.Pos ((bond x y - bond x (f.r y)) -
      (bond (f.r x) y - bond (f.r x) (f.r y))) := by
    convert hp using 1
    simp only [bond,delta,Bool.not_false,Bool.not_true,mul_sub,sub_mul]
    abel
  have ht := f.heat_pos h hc _ he
  simp only [mul_sub,trace_sub,Complex.sub_re] at ht
  have hs : numerator c g x y = numerator c g (f.r x) (f.r y) := h.1.num c _ _
  have hu : numerator c g x (f.r y) = numerator c g (f.r x) (f.r (f.r y)) := h.1.num c _ _
  rw [f.inv] at hu
  unfold numerator at hs hu ⊢
  linarith only [ht,hs,hu]

end Fold
end Half
