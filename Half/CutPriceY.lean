module

public import Half.Blend
public import Half.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Inequalities for the norm after a quarter cut and a free border. -/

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

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


variable {σ τ : Equiv.Perm U}

theorem quarters (h : l = q*4) (he : Function.Commute σ.symm τ.symm)
    (f : ZMod 4 → Panel a U w q → ℝ) (C : ZMod 4 → ℝ)
    (hc : ∀ i, expense hr (twin τ (f i)) (C i))
    (hd : (∑ i, C i) / 2 + 8*r*w/q ≤ d) :
    expense hr (stack h f) d := by
  have hm := fun i => (charge_iff hr _ σ _ _).mp (hc i)
  unfold Charge at hm
  choose D hD using hm
  rw [expense,charge_iff hr _ σ]
  refine ⟨(∑ i, D i)/2,?_⟩
  filter_upwards [eventually_all.mpr hD] with e hu
  rw [roll_stack]
  let s := (↑(2*2^e:ℕ):ℝ)
  apply stack_cost hr h (by decide) τ _ (fun i => D i + s*C i)
  · intro i
    rw [← roll_twin _ _ _ he]
    exact hu i
  rw [sum_add_distrib,← Finset.mul_sum]
  have ht := unit_rent hr (q*2) w (2*2^e)
  have hh : 4 * rent r (dim a (q*2)) (dim a (w*(2*2^e))) ≤
      2 * s * (8*r*w/q) := by
    refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    change 4 * (s * (8*r*w/↑(q*2:ℕ))) = _
    rw [Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div]
    ring
  have hs : 0 ≤ s := by unfold s; positivity
  rw [Nat.cast_ofNat]
  change _ + _ ≤ 2 * ((∑ i, D i)/2+s*d)
  linarith only [hh,mul_le_mul_of_nonneg_left hd hs]

include hr in
theorem remote_rent (hn : a*l ≤ side n) (w j : ℕ) [NeZero w] [NeZero j] :
    rent r n (dim a (w*j)) ≤ j * (8*r*w/l) := by
  have ha : 0 < (a:ℝ) := Nat.cast_pos.mpr (NeZero.pos a)
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have := hr.nn
  refine (rent_le hr.nn _ _).trans ?_
  rw [dim_side hr.ge]
  push_cast
  apply le_trans (b := 8*r*(a*(w*(j:ℝ))) / (a*l))
  · exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hl) (by exact_mod_cast hn)
  exact le_of_eq (by field_simp)

theorem border_price (hh : 2*(a*l) ≤ side p) (he : Function.Commute σ.symm τ.symm)
    (f : Panel a U w l → ℝ) (hc : expense hr (twin τ f) c)
    (hd : c / 2 + 8*r*w/l ≤ d) : (kit hr g w U).costs f d := by
  have hu := (charge_iff hr _ σ _ _).mp hc
  rw [charge_iff hr g σ]
  obtain ⟨D,hD⟩ := hu
  refine ⟨D/2,?_⟩
  let j := side p-a*l
  have h₁ := dim_side hr.ge l
  have h₂ := side_pos (dim a l)
  have h₃ : 4 ≤ side (dim a l) := by unfold side; omega
  have : NeZero j := ⟨by unfold j; omega⟩
  let n := 2*j-4
  have hn : side n = 2*j := by unfold side n j; omega
  filter_upwards [hD] with e hu
  rw [roll_twin _ _ _ he] at hu
  apply window_cost hr g (show side p = side (dim a l)+j by unfold j; omega) hn τ _ hu
  have h₄ := remote_rent hr (show a*l ≤ side (dim a (l*2)) by rw [dim_side hr.ge]; nlinarith)
    w (2*2^e)
  have h₅ := remote_rent hr (show a*l ≤ side n by unfold j at hn; omega) w (2*2^e)
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (2*2^e))]

end Sheet
end Half
