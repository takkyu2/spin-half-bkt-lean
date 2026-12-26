module

public import Half.TapBond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four incident bonds per site. Two bounds for the total disturbance. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]


structure Four (g : Net E X) : Prop where
  nl : NoLoop g
  deg : ∀ (V : X → ℝ), ∑ e, (V (g e false) + V (g e true)) = 4 * ∑ x, V x

theorem four (n p : ℕ) : Four (gridNet n p) := by
  refine ⟨grid_noloop n p, fun V => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,gridNet,rectTip,↓reduceIte,Bool.false_eq_true,sum_add_distrib]
  have hh : ∑ x : Rect n p, V (x.1+1,x.2) = ∑ x, V x := by
    simpa [Prod.add_def] using Equiv.sum_comp (Equiv.addRight ((1,0) : Rect n p)) V
  have hv : ∑ x : Rect n p, V (x.1,x.2+1) = ∑ x, V x := by
    simpa [Prod.add_def] using Equiv.sum_comp (Equiv.addRight ((0,1) : Rect n p)) V
  rw [hh,hv]
  ring

def weightSq (f : U → X → ℝ) := ∑ x, siteSq f x

def disturbance (g : Net E X) (ρ : M X) (f : U → X → ℝ) :=
  read ρ (noise (fun u => test (f u)) (exchange g))

def charge (g : Net E X) (ρ : M X) (v : X → ℝ) :=
  ∑ e, read ρ (lead v (g e false) (g e true))

variable {g : Net E X} {ρ : M X} {f : U → X → ℝ} {A : ℝ}

omit [DecidableEq X] in
theorem Four.budget (h : Four g) (f : U → X → ℝ) :
    ∑ e, Polar.budget f (g e false) (g e true) = 8 * weightSq f := by
  simp only [Polar.budget,← Finset.mul_sum,h.deg,weightSq]
  ring

theorem Four.disturbance_le (h : Four g) (hd : Density ρ) (f : U → X → ℝ) :
    disturbance g ρ f ≤ 4 * weightSq f := by
  rw [disturbance,exchange,noise_sum,read_sum]
  calc
    _ ≤ ∑ e, Polar.budget f (g e false) (g e true)/2 := sum_le_sum fun e _ =>
      (le_abs_self _).trans (raw_noise hd f (h.nl e).symm)
    _ = _ := by rw [← Finset.sum_div,h.budget]; ring

theorem Four.disturbance_error (h : Four g) (hd : Density ρ) (ha : ∀ x, siteSq f x ≤ A) :
    disturbance g ρ f ≤ (∑ u, charge g ρ (f u)) + 32 * A * weightSq f := by
  rw [disturbance,exchange,noise_sum,read_sum]
  unfold charge
  rw [sum_comm (f := fun u e => read ρ (lead (f u) (g e false) (g e true)))]
  calc
    _ ≤ ∑ e, ((∑ u, read ρ (lead (f u) (g e false) (g e true))) +
        4 * A * Polar.budget f (g e false) (g e true)) := by
      apply sum_le_sum
      intro e _
      have he := (abs_le.mp (bond_noise hd f (h.nl e).symm)).2
      have hx : Polar.budget f (g e false) (g e true) ≤ 4 * A := by
        unfold Polar.budget; linarith [ha (g e false),ha (g e true)]
      have hy : 0 ≤ Polar.budget f (g e false) (g e true) := by
        unfold Polar.budget siteSq; positivity
      linarith only [he,mul_le_mul_of_nonneg_right hx hy]
    _ = _ := by rw [sum_add_distrib,← Finset.mul_sum,h.budget]; ring

end Polar
end Half
