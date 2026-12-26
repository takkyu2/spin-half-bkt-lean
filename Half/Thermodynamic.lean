module

public import Half.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical square response at nonzero momentum along arbitrary cofinal sequences. -/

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


def localValue (c : ℝ) (i : ℕ) :=
  limUnder atTop (fun n => marginal (n := n) c n i)

def partialSum (c q : ℝ) (l : ℕ) := ends (fun i => cs q i * localValue c i) (2*l+1)

def value (c q : ℝ) := limUnder atTop (fun n => transverse c n (pick q n))

variable {f : ℕ → ℝ} {ν : ℕ → ℕ}

theorem near (hq : q ∈ Set.Ioo 0 Real.pi) (hf : Tendsto f atTop (𝓝 q)) :
    ∀ᶠ i in atTop, f i ∈ Set.Ioo 0 Real.pi :=
  hf.eventually (isOpen_Ioo.mem_nhds hq)

theorem approximate (hc : 0 ≤ c) (hq : q ∈ Set.Ioo 0 Real.pi) {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℝ, ∀ {ν : ℕ → ℕ} {f : ℕ → ℝ}, Tendsto ν atTop atTop → Tendsto f atTop (𝓝 q) →
      (∀ᶠ i in atTop, allowed (ν i) (f i)) →
      ∀ᶠ i in atTop, dist (transverse c (ν i) (f i)) z ≤ ε := by
  have hm := margin_pos hq
  have ht := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_add_atTop_nat 1)).const_div_atTop (4*charge c)
  obtain ⟨l,hl,h₀⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (show 0 < margin q/2 * (ε/2) by positivity))).exists
  refine ⟨partialSum c q l,?_⟩
  intro ν f hv hf ha
  have hsum (j : ℕ) :
      Tendsto (fun i => part c (ν i) (ν i) (f i) j) atTop (𝓝 (cs q j * localValue c j)) := by
    obtain ⟨x,hx⟩ := marginal_limit hc j
    rw [localValue,hx.limUnder_eq]
    exact (Real.continuous_cos.continuousAt.tendsto.comp
      (hf.mul_const (j:ℝ))).mul (hx.comp hv)
  have htr : Tendsto (fun i => ends (part c (ν i) (ν i) (f i)) (2*l+1)) atTop
      (𝓝 (partialSum c q l)) :=
    (hsum 0).add ((tendsto_finsetSum _ fun j _ => hsum j).const_mul _)
  filter_upwards [ha,near hq hf,(margin_limit hf).eventually_const_lt (half_lt_self hm),
    hv.eventually (eventually_ge_atTop (2*(2*l+1))),
    Metric.tendsto_nhds.mp htr _ (half_pos he)] with i hi h₁ h₂ h₃ h₄
  have h₅ := tail_estimate hc hl (by unfold side; omega : 2*(2*l+1) ≤ side (ν i)) h₁ hi
  have h₆ := (h₅.trans_lt h₀).trans (mul_lt_mul_of_pos_right h₂ (half_pos he))
  have h₇ := lt_of_mul_lt_mul_left h₆ (margin_pos h₁).le
  exact (dist_triangle _ _ _).trans ((add_le_add h₇.le h₄.le).trans_eq (add_halves _))

theorem chosen (hc : 0 ≤ c) (hq : q ∈ Set.Ioo 0 Real.pi) :
    Tendsto (fun n => transverse c n (pick q n)) atTop (𝓝 (value c q)) := by
  have he : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℝ, (∃ x, Tendsto v atTop (𝓝 x)) ∧
      ∀ᶠ i in atTop, dist (transverse c i (pick q i)) (v i) ≤ ε := by
    intro ε hε
    obtain ⟨z,h⟩ := approximate hc hq hε
    exact ⟨fun _ => z,⟨_,tendsto_const_nhds⟩,h tendsto_id (pick_limit q)
      (Eventually.of_forall (pick_allowed q))⟩
  obtain ⟨x,hx⟩ := approx_limit he
  rwa [value,hx.limUnder_eq]

theorem arbitrary (hc : 0 ≤ c) (hq : q ∈ Set.Ioo 0 Real.pi)
    (hv : Tendsto ν atTop atTop) (hf : Tendsto f atTop (𝓝 q))
    (ha : ∀ᶠ i in atTop, allowed (ν i) (f i)) :
    Tendsto (fun i => transverse c (ν i) (f i)) atTop (𝓝 (value c q)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨z,hz⟩ := approximate hc hq (by positivity : 0 < ε/3)
  have h := le_of_tendsto ((chosen hc hq).dist tendsto_const_nhds)
    (hz tendsto_id (pick_limit q) (Eventually.of_forall (pick_allowed q)))
  rw [dist_comm] at h
  filter_upwards [hz hv hf ha] with i hi
  exact (dist_triangle _ _ _).trans_lt ((add_le_add hi h).trans_lt (by linarith only [he]))

end Wave

end Clock
end Half
