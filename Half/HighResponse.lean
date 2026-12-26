module

public import Half.CurrentEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The ordered response vanishes throughout the massive phase. Joint zero limits in this phase follow from the uniform modulus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY


open Real

variable {b : ℝ}

set_option exponentiation.threshold 8000


open Spec

theorem response_const (hb : 0 < b) (hs : Short b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n q, allowed n q → |F b n q - F b n 0| ≤ C*q^2 := by
  obtain ⟨C,hC,hh⟩ := Kubo.quadratic_loss hb hs
  exact ⟨C+1,by linarith,fun n q hq =>
    (hh n q hq).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (sq_nonneg _))⟩

theorem hot_small (hb : 0 < b) (hs : Short b)
    {ν : ℕ → ℕ} {f : ℕ → ℝ} {q C : ℝ}
    (hv : Tendsto ν atTop atTop) (hf : Tendsto f atTop (𝓝 q))
    (ha : ∀ᶠ j in atTop, allowed (ν j) (f j))
    (h : ∀ n p, allowed n p → |F b n p - F b n 0| ≤ C*p^2) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 (C*q^2)) ∧
      ∀ᶠ j in atTop, F b (ν j) (f j) ≤ g j := by
  have hu : Tendsto (fun j => F b (ν j) 0) atTop (𝓝 0) := by
    rw [F_eq]
    simp_rw [Clock.zero_F hb.le _ false]
    exact (hs.2.1 false).comp hv
  refine ⟨fun j => C*f j^2 + F b (ν j) 0,?_,?_⟩
  · simpa only [add_zero] using ((hf.pow 2).const_mul C).add hu
  exact ha.mono fun j hj => sub_le_iff_le_add.mp (abs_le.mp (h _ _ hj)).2

theorem high_limit (hb : 0 < b) (hs : Short b) : transverseLimit b = 0 := by
  obtain ⟨C,_,h⟩ := response_const hb hs
  have hu (q : ℝ) (hq : q ∈ Set.Ioo 0 π) : planeF b q ≤ C*q^2 := by
    have hv := Clock.Wave.pick_limit q
    have ha : ∀ᶠ j in atTop, allowed (id j) (Clock.Wave.pick q j) :=
      Eventually.of_forall (Clock.Wave.pick_allowed q)
    obtain ⟨g,hg,hg'⟩ := hot_small hb hs tendsto_id hv ha h
    have ht := Clock.nonzero_limit hb hq tendsto_id hv ha
    rw [← planeF_eq,← F_eq] at ht
    exact le_of_tendsto_of_tendsto ht hg hg'
  rw [transverseLimit_eq hb]
  refine le_antisymm ?_ (Clock.tr_bounds hb).1
  have hv : Tendsto (fun q : ℝ => C*q^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.pow 2).const_mul C
  have hh := Clock.ordered_limit hb
  rw [← planeF_eq] at hh
  refine le_of_tendsto_of_tendsto hh hv ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with q hq
  exact hu q hq

theorem joint_high_limit (hb : 0 < b) (hs : Short b)
    {ν : ℕ → ℕ} {f : ℕ → ℝ} (hv : Tendsto ν atTop atTop) (hf : Tendsto f atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, allowed (ν j) (f j)) :
    Tendsto (fun j => F b (ν j) (f j)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := response_const hb hs
  obtain ⟨g,hg,hu⟩ := hot_small hb hs hv hf ha h
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ hu
  rw [F_eq]
  exact Eventually.of_forall fun _ => (Clock.F_bounds hb.le ..).1

theorem positive_transverse (hb : 0 < b) (hz : μ b = 0) : 0 < transverseLimit b := by
  rw [transverseLimit_eq hb]
  obtain ⟨hp,he⟩ := Clock.even_bounds hb hz false
  exact hp.trans (he.trans_lt (Clock.separation hb hz false))

end Half
