module

public import Half.HopCost
public import QXY.DoubleBox
public import QXY.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Uniform pressure cost of U(1) twists, with the exact spin-half kinetic prefactor. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix ComplexConjugate

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {g : Net E X} {c : ℝ}

theorem avg_network (g : Net E X) (c : ℝ) (φ : E → ℝ) :
    network 0 c g (neutral E) - network 0 c g (tag φ) +
    (network 0 c g (neutral E) - network 0 c g (tag (-φ))) =
    (c:ℂ) • ∑ e, ((2 * (1-Real.cos (φ e)) : ℝ) : ℂ) • backforth g e := by
  simp only [network,install,← smul_sub,← smul_add,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  have ht (b : Bool) : (1:ℂ) - tag φ (e,b) + (1 - tag (-φ) (e,b)) =
      ((2 * (1-Real.cos (φ e)) : ℝ) : ℂ) := by
    simp only [tag,Pi.neg_apply]
    have h := cos_pair (φ e) b
    push_cast at h ⊢
    linear_combination -h
  simp only [Fintype.sum_bool,neutral,← sub_smul,← add_smul,ht,backforth,smul_add]

omit [Fintype E] in
theorem tag_neg (φ : E → ℝ) : tag (-φ) = fun a => conj (tag φ a) := by
  funext a
  simp only [tag,spinPhase,Pi.neg_apply,cis_conj]
  split <;> simp

theorem net_cost (hg : NoLoop g) (hc : 0 ≤ c) (φ : E → ℝ) :
    netZ 0 c g (neutral E) ≤ Real.exp (c/2 * ∑ e, φ e ^ 2) * netZ 0 c g (tag φ) := by
  let A := network 0 c g (neutral E)
  let r := c/2 * ∑ e, φ e ^ 2
  have ha : A.IsHermitian := network_hermitian 0 c hg (neutral_paired _)
  have hp : 0 ≤ (exp A).trace.re := (netZ_pos 0 c hg (neutral_paired _)).le
  have he (ψ : E → ℝ) :=
    tangent_shift ha (network_hermitian 0 c hg (tag_paired ψ)) r
  have h₁ := he φ
  have h₂ := he (-φ)
  have hn : (exp (network 0 c g (tag (-φ)))).trace.re = (exp (network 0 c g (tag φ))).trace.re := by
    rw [tag_neg]
    exact netZ_conj 0 c g _
  rw [hn] at h₂
  have hcost : (exp A * ((A - network 0 c g (tag φ)) +
      (A - network 0 c g (tag (-φ))))).trace.re ≤ 2*r*(exp A).trace.re := by
    rw [avg_network,show 2*r = c * ∑ e, φ e ^ 2 by unfold r; ring,
      Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [Finset.mul_sum,trace_sum,Complex.re_sum,Finset.sum_mul]
    refine sum_le_sum fun e _ => ?_
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have hu := thermal_hop ha hg e
    exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.cos_le_one _)))).trans (mul_le_mul_of_nonneg_right (cost_cos _) hp)
  change (exp A).trace.re ≤ Real.exp r * (exp (network 0 c g (tag φ))).trace.re
  simp only [mul_add,mul_sub,trace_add,trace_sub,Complex.sub_re,Complex.add_re] at hcost h₁ h₂
  linarith only [hcost,h₁,h₂]


def distributed {n p : ℕ} (u : ℝ) (e : Edge n p) := if e.2 then 0 else u / side n

theorem distribute (c : ℝ) (n p : ℕ) (u : ℝ) :
    boxZ 0 c n p u 0 = netZ 0 c (gridNet n p) (tag (distributed u)) := by
  apply netZ_gauge _ _ _ (fun x => (x.1.val:ℝ) * (u / side n))
  rintro ⟨⟨x,y⟩,d⟩
  cases d
  · simp only [gridNet,rectTip,angles,seamX,seamY,lastCoord,distributed,
      Bool.not_false,Bool.true_and,Bool.false_and,decide_eq_true_eq,Bool.false_eq_true,
      ite_true,ite_false,add_zero,plus_one_val]
    have hs := side_pos n
    split
    · rename_i h
      have h' : (x.val : ℝ) + 1 = (side n:ℝ) := by exact_mod_cast h
      rw [← h']
      push_cast
      field_simp
      ring
    · push_cast
      ring
  simp [gridNet,rectTip,angles,seamX,seamY,distributed]

theorem dist_square (n p : ℕ) (u : ℝ) :
    ∑ e : Edge n p, distributed u e ^ 2 = u^2 * side p / side n := by
  have hs := side_pos n
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,distributed,ite_true,Bool.false_eq_true,ite_false,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,sum_const,
    card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
  field_simp

theorem box_cost (hc : 0 ≤ c) (n p : ℕ) (u : ℝ) :
    Real.exp (-(c/2)*(u^2 * side p / side n)) ≤ boxZ 0 c n p u 0 / freeZ 0 c n p := by
  have h := net_cost (grid_noloop n p) hc (distributed u)
  rw [dist_square,← distribute,← freeZ_eq] at h
  rw [neg_mul,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (freeZ_pos ..),
    one_mul,mul_comm]
  exact h

theorem ratio_cost (hc : 0 ≤ c) (n p : ℕ) :
    Real.exp (-c*((Real.pi/2)^2 * side p / side n)) ≤ ratio 0 c n p := by
  refine le_trans ?_ (ratio_lower hc 0 n p)
  rw [dropX,sub_sub_cancel,show -c*((Real.pi/2)^2 * side p / side n) =
    -(c/2)*((Real.pi/2)^2 * side p / side n) + -(c/2)*((Real.pi/2)^2 * side p / side n) by ring,
    Real.exp_add,← sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (box_cost hc n p _) _

end Half
