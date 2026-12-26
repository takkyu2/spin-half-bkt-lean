module

public import Half.Register
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The thermodynamic cylinder pressure controls the real bare transfer in the clock limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]


open Form Cylinder

theorem bare_limit (hr : 0 ≤ r) (n p : ℕ) :
    Tendsto (fun k => (bare p k r ^ side n).trace) atTop (𝓝 (freeZ 0 (2*r) n p)) := by
  simpa only [hol_zero,mul_one] using! total_limit hr n p false

theorem short (hr : 0 ≤ r) (p : ℕ) :
    Below (fun k => bare p k r) (bulk (2*r) p) := by
  apply below_of_trace (bulk_pos (by positivity) _)
  intro d hd
  obtain ⟨t,⟨ht,n,⟨m,hm⟩,hz⟩,h⟩ := exists_lt_of_csInf_lt (Cylinder.nonempty (2*r) p) hd
  have hn := side_ne_zero n
  refine ⟨m,by omega,freeZ 0 (2*r) n p,?_,?_⟩
  · rw [hz,← pow_mul,show 2*m = side n by omega]
    exact pow_lt_pow_left₀ h ht.le hn
  simp only [moment_symm (bare_symm ..),show 2*m = side n by omega]
  exact bare_limit hr n p

theorem short_pow (hr : 0 ≤ r) (p m : ℕ) :
    Below (fun k => bare p k r ^ m) (bulk (2*r) p ^ m) := by
  have hb := bulk_pos (show 0 ≤ 2*r by positivity) p
  intro d hd
  have hx : Tendsto (fun x : ℝ => x^m) (𝓝[>] (bulk (2*r) p)) (𝓝 (bulk (2*r) p ^ m)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.pow _)
  obtain ⟨t,ht,he⟩ := ((eventually_mem_nhdsWithin (a := bulk (2*r) p) (s := Set.Ioi _)).and
    (hx.eventually (gt_mem_nhds hd))).exists
  have ht' : bulk (2*r) p < t := ht
  have hp := hb.trans ht'
  filter_upwards [short hr p t ht'] with k hk
  have hg (q : ℕ) : Bdd (bare p k r ^ q) (t ^ q) := by
    induction q with
    | zero =>
      rw [pow_zero,pow_zero]
      exact bound zero_lt_one (fun _ => by simp)
    | succ q ih =>
      rw [pow_succ,pow_succ]; exact ih.prod hk (by positivity) hp
  exact (hg m).mono (le_of_lt he)

def dim (a m : ℕ) := a*m-4

omit [NeZero a] in
theorem dim_side (ha : 4 ≤ a) (m : ℕ) [NeZero m] : side (dim a m) = a*m := by
  have hm : 4 ≤ a*m := ha.trans (Nat.le_mul_of_pos_right _ (NeZero.pos m))
  exact Nat.sub_add_cancel hm

omit [NeZero a] in
theorem even_product (ha : Even a) (m : ℕ) : Even (a*m) := ha.mul_right _

end Sheet
end Half
