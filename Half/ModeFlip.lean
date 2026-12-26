module

public import Half.ModeGamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact axis and sublattice symmetries in an even square. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable [NeZero n]


theorem minus_char (h : Even n) : ∃ t : ZMod n, ZMod.stdAddChar t = -1 := by
  obtain ⟨m,he⟩ := h
  have hn := NeZero.pos n
  have hm : 0 < m := by omega
  have ha : (m : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hm (by omega)
  have hb : (m : ZMod n) + m = 0 := by
    rw [← Nat.cast_add,← he,ZMod.natCast_self]
  refine ⟨m,?_⟩
  have hs : ZMod.stdAddChar (m : ZMod n) ^2 = 1 := by
    rw [sq,← AddChar.map_add_eq_mul,hb,AddChar.map_zero_eq_one]
  rcases sq_eq_one_iff.mp hs with hx|hx
  · apply False.elim
    apply ha
    apply ZMod.injective_stdAddChar
    simpa using hx
  exact hx

theorem antipode (h : Even n) : ∃ t : G n, ∀ b, χ t (step b) = -1 := by
  obtain ⟨t,ht⟩ := minus_char h
  refine ⟨(t,t),fun b => ?_⟩
  cases b <;> simp [step,χ,ht]

theorem gamma_neg {t : G n} (h : ∀ b, χ t (step b) = -1) (k : G n) : γ (t+k) = -γ k := by
  simp only [γ,axis,χ_sum,h,neg_mul,one_mul,Complex.neg_re]
  ring

theorem sym_filter (h : Even n) (f : ℝ → ℝ) :
    ∑ k : G n, f (γ k) = ∑ k : G n, (f (γ k) + f (-γ k))/2 := by
  obtain ⟨t,ht⟩ := antipode h
  have he := Equiv.sum_comp (Equiv.addLeft t) (fun k => f (γ k))
  simp only [Equiv.coe_addLeft,gamma_neg ht] at he
  rw [← Finset.sum_div,sum_add_distrib,he]
  ring

theorem swap_axis (k : G n) (b : Bool) : axis k.swap b = axis k (!b) := by
  cases b <;> simp [axis,χ,step]

theorem swap_gamma (k : G n) : γ k.swap = γ k := by
  simp only [γ,swap_axis,Bool.not_false,Bool.not_true,add_comm]

theorem axis_filter (b : Bool) (f : ℝ → ℝ) :
    ∑ k : G n, axis k b * f (γ k) = ∑ k : G n, γ k * f (γ k) := by
  have he := Equiv.sum_comp (Equiv.prodComm (ZMod n) (ZMod n))
    (fun k => axis k false * f (γ k))
  simp only [Equiv.prodComm_apply,swap_gamma,swap_axis,Bool.not_false] at he
  have ht : ∑ k : G n, γ k * f (γ k) =
      ∑ k : G n, (axis k false * f (γ k) + axis k true * f (γ k)) / 2 := by
    refine sum_congr rfl fun k _ => ?_
    rw [γ]; ring
  rw [ht,← Finset.sum_div,sum_add_distrib,he]
  cases b <;> linarith

end Modes
end Half
