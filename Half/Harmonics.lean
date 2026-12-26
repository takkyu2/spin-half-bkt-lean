module

public import Half.RowTrace
public import Half.Rational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order of all nonzero modes on even square tori by termwise spectral comparison. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


def part (c : ℝ) (n p : ℕ) (q : ℝ) (i : ℕ) := cs q i * marginal c p (i : Coord n)

def poly (c : ℝ) (n p k : ℕ) (q : ℝ) (s : Finset ℕ) :=
  ∑ i ∈ s, cs q i * raw p k c (i-1) (side n-1-i)

theorem poly_limit (hc : 0 ≤ c) {s : Finset ℕ} (hs : s ⊆ Ico 1 (side n)) (p : ℕ) (q : ℝ) :
    Tendsto (fun k => (side p:ℝ) * poly c n p k q s) atTop
      (𝓝 (-(∑ i ∈ s, part c n p q i) * freeZ 0 c n p)) := by
  simp only [poly,Finset.mul_sum,part,← sum_neg_distrib,Finset.sum_mul]
  refine tendsto_finsetSum _ fun i hi => ?_
  have h := mem_Ico.mp (hs hi)
  simpa only [mul_left_comm (side p:ℝ),mul_assoc,mul_neg,neg_mul] using
    (raw_limit hc h.1 h.2 p).const_mul (cs q i)

theorem pol_range (hc : 0 ≤ c) (hq : allowed n q) (p : ℕ) :
    pol c n p q = ∑ i ∈ range (side n), part c n p q i := by
  rw [series hc hq,coord_sum]
  exact sum_congr rfl fun i hi => by rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]; rfl

theorem pol_ico (hc : 0 ≤ c) (hq : allowed n q) (p : ℕ) :
    pol c n p q = marginal c p (0:Coord n) + ∑ i ∈ Ico 1 (side n), part c n p q i := by
  rw [pol_range hc hq,← sum_range_add_sum_Ico _ (show 1 ≤ side n by unfold side; omega),
    sum_range_one,part,cs,Nat.cast_zero,Nat.cast_zero,mul_zero,Real.cos_zero,one_mul]

theorem pol_mono (hc : 0 ≤ c) (hn : Even (side n)) (h₁ : allowed n q) (h₂ : allowed n r)
    (hq : q ∈ Set.Ioo 0 Real.pi) (hr : r ∈ Set.Ioo 0 Real.pi) (h : q ≤ r) (p : ℕ) :
    pol c n p q ≤ pol c n p r := by
  have he (k) : poly c n p k r (Ico 1 (side n)) ≤ poly c n p k q (Ico 1 (side n)) := by
    obtain ⟨w,a,b,hw,hf⟩ := raw_expand p k c
    simp only [poly,hf,Finset.mul_sum]
    rw [sum_comm,sum_comm (s:=Ico 1 (side n))]
    refine sum_le_sum fun z _ => ?_
    simp_rw [mul_left_comm _ (w z),← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (scalar_mono _ _ hn h₁ h₂ hq hr h) (hw _)
  have hu := le_of_tendsto_of_tendsto'
    (poly_limit hc (Subset.rfl : Ico 1 (side n) ⊆ _) p r)
    (poly_limit hc (Subset.rfl : Ico 1 (side n) ⊆ _) p q)
    (fun k => mul_le_mul_of_nonneg_left (he k) (side_pos p).le)
  rw [pol_ico hc h₁,pol_ico hc h₂]
  exact add_le_add_right (neg_le_neg_iff.mp (le_of_mul_le_mul_right hu (freeZ_pos ..))) _

theorem order (hc : 0 ≤ c) (hn : Even (side n)) (h₁ : allowed n q) (h₂ : allowed n r)
    (hq : q ∈ Set.Ioo 0 Real.pi) (hr : r ∈ Set.Ioo 0 Real.pi) (h : q ≤ r) :
    transverse c n q ≤ transverse c n r := by
  simpa only [square] using pol_mono hc hn h₁ h₂ hq hr h n

end Wave

end Clock
end Half
