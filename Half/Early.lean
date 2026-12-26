module

public import Half.StressCost
public import Half.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Base of the induction. An extensive bound on the initial charge covers a long initial interval. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} (hr : Ready ρ a)
  (Q : Mass.Witness (prob hr m l (Label K)))


def early (ρ : ℝ) (n : ℕ) := 10^30*(n:ℝ) ≤ ρ/10^100

def hazard (ρ : ℝ) (f : ι → Sites m l) (z : Photo a K m l) :=
  1/16 * ∑ i, ρ/10^30 * patch z (f i)

theorem hazard_cost (K : ℕ) (hc : cold ρ a) (hi : Function.Injective f) :
    (prob hr m l (Label K)).Cost (hazard ρ f) (1+Fintype.card ι) := by
  apply Mass.check
  intro Q
  have hh (b : Bool) : Function.Injective (fun i => f i+Modes.dir b) :=
    fun _ _ h => hi (add_right_cancel h)
  change Q.E (fun z => hazard ρ f z) ≤ _
  simp only [hazard,patch,mul_add,sum_add_distrib,Q.add,Q.mul]
  have h₁ := stress_cost hr Q hc hi false
  have h₂ := stress_cost hr Q hc (hh false) true
  have h₃ := stress_cost hr Q hc (hh true) false
  have h₄ := stress_cost hr Q hc hi true
  simp only [Q.mul,← mul_sum] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,Q.nn,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

theorem hazard_lb (hc : cold ρ a) (z : Photo a K m l) (h : ∀ i, active n (f i) z) :
    ρ/10^55*Fintype.card ι ≤ hazard ρ f z := by
  rw [hazard,mul_sum]
  have he (i) : ρ/10^55 ≤ 1/16*(ρ/10^30*patch z (f i)) := by
    linarith only [hc.pos,mul_le_mul_of_nonneg_left (patch_lb z (f i) (h i)) hc.pos.le]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (↑(Fintype.card ι):ℝ)]
    using sum_le_sum (s:=univ) (fun i _ => he i)

omit [NeZero a] in
theorem shape_large (hc : cold ρ a) (m l : ℕ) [NeZero m] [NeZero l] :
    1 ≤ shape ρ m l := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : 1 ≤ (m:ℝ)/l + (l:ℝ)/m := by
    rcases le_total (m:ℝ) l with h|h
    · exact ((one_le_div hm).mpr h).trans (le_add_of_nonneg_left (by positivity))
    exact ((one_le_div hl).mpr h).trans (le_add_of_nonneg_right (by positivity))
  exact one_le_mul_of_one_le_of_one_le (by linarith [Box.cold_huge hc]) hp

theorem start (K : ℕ) (hc : cold ρ a) (he : early ρ n) : Sparse hr K n := by
  intro m l _ _ _ _ _ _ ι _ f hf
  refine ((hazard_cost hr K hc hf.injective).markov (a:=ρ/10^55*Fintype.card ι)
    (fun z hz => hazard_lb hc z hz)).trans (Real.exp_le_exp.mpr ?_)
  have hh : 1+rate ρ n ≤ ρ/10^55 := by
    unfold rate; unfold early at he
    linarith [Box.cold_huge hc]
  linarith [shape_large hc m l,mul_le_mul_of_nonneg_right hh
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]


end Vortex

end Sheet
end Half
