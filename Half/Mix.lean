module

public import Half.Toll
public import Half.Paint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Clustering of compact bond phases by the energy of any separating real potential. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


def toll (φ : E → ℝ) := ∑ e, if φ e ≠ 0 then (2:ℝ) else 0
def ch (c : ℝ) (g : Net E X) (φ : E → ℝ) := netZ 0 c g (tag φ) / netZ 0 c g (neutral E)
def reaches (g : Net E X) (φ : E → ℝ) (f : X → ℝ) (t : ℝ) : Prop :=
  ∀ e, φ e ≠ 0 → ∀ b, f (g e b) = t

theorem cluster (hc : 0 ≤ c) {g : Net E X} (hg : NoLoop g)
    {f : X → ℝ} {φ ψ : E → ℝ} {t : ℝ} (ht : 0 < t)
    (hφ : reaches g φ f t) (hψ : reaches g ψ f 0) (hf : ∀ e, |slope g f e| ≤ 1) :
    |ch c g (φ+ψ) - ch c g φ * ch c g ψ| ≤
      4 * Real.exp (c * (toll φ + toll ψ + ∑ e, slope g f e ^ 2) - t) := by
  let d (e : E) := decide (φ e ≠ 0 ∨ ψ e ≠ 0)
  let s (e : E) := decide (φ e ≠ 0)
  have hd (e) (he : d e = false) : φ e = 0 ∧ ψ e = 0 := by simpa [d] using he
  have hs (e) (he : φ e ≠ 0) : ψ e = 0 := by
    by_contra hv
    exact ht.ne ((hψ e hv false).symm.trans (hφ e he false))
  have hh : atHeight g d s f t := by
    intro e he b
    by_cases h : φ e = 0
    · simp [d,h] at he
      simpa [s,h] using hψ e he b
    simpa [s,h] using hφ e h b
  have hh' : atHeight g d s (-f) (-t) := by intro e he b; cases hs' : s e <;> simp [hh e he b,hs']
  have hn (e) : slope g (-f) e = -slope g f e := by simp [slope]; ring
  have hp := boost_le hc hg hh hf
  have hm := boost_le hc hg hh' (fun e => by rw [hn,abs_neg]; exact hf e)
  have hcost : bill g d f = toll φ + toll ψ + ∑ e, slope g f e ^ 2 := by
    simp only [bill,toll,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : φ e = 0
    · simp [d,h]
    simp [d,h,hs e h]
  rw [show bill g d (-f) = bill g d f by simp [bill,hn]] at hm
  rw [hcost] at hp hm
  have hz := raw_mix hc hg d s (tag_paired (φ+ψ)) (tag_norm _) (by
    intro e b he
    simp [tag,(hd e he).1,(hd e he).2])
  have h₀ : field s (tag (φ+ψ)) false = tag ψ := by
    funext ⟨e,b⟩
    by_cases h : φ e = 0
    · simp [field,tag,s,h]
    simp [field,tag,s,h,hs e h]
  have h₁ : field s (tag (φ+ψ)) true = tag φ := by
    funext ⟨e,b⟩
    by_cases h : φ e = 0
    · simp [field,tag,s,h]
    simp [field,tag,s,h,hs e h]
  rw [h₀,h₁,mul_comm (netZ 0 c g (tag ψ))] at hz
  have hu := (mul_le_mul_of_nonneg_left hz (Real.exp_pos t).le).trans
    (even_cost hc (hops_good g d) (freq s) ht.le)
  have hpos := netZ_pos 0 c hg (neutral_paired E)
  unfold ch
  rw [div_mul_div_comm,← sq,show netZ 0 c g (tag (φ + ψ)) / netZ 0 c g (neutral E) =
      netZ 0 c g (tag (φ + ψ)) * netZ 0 c g (neutral E) / netZ 0 c g (neutral E)^2 by
        field_simp,← sub_div]
  rw [abs_div,abs_of_pos (pow_pos hpos 2),Real.exp_sub,div_le_iff₀ (pow_pos hpos 2)]
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _)]
  linarith only [hu,hp,hm]


end Mix
end Half
