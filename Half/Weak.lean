module

public import Half.TapScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two forms of the weak-measurement estimate, with a bit per test. -/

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


variable {g : Net E X} {ρ : M X} {f : U → X → ℝ} {v : U → E → ℝ} {d L D ε : ℝ}

structure Fine (r L d ε : ℝ) : Prop where
  rp : 0 < r
  dp : 0 < d
  err : 34*d^2*L^4 + 2/(r*d^2) ≤ ε

structure Tests (g : Net E X) (f : U → X → ℝ) (v : U → E → ℝ) (L : ℝ) : Prop where
  disjoint : Separate v
  localCost : ∀ x, siteSq f x ≤ L^2
  totalCost : weightSq f ≤ Fintype.card U * L^2
  probe : ∀ u i, |test (f u) i| ≤ L
  source : ∀ u i, |drive g (v u) i| ≤ L

theorem weak (h : Four g) (hk : Dom g r) (hρ : Available (exchange g) r D ρ)
    (hD : D ≤ Fintype.card U) (hc : Fine r L d ε) (ht : Tests g f v L) :
    ∑ u, pairing g ρ (f u) (v u) ≤
      (∑ u, charge g ρ (f u)) + (∑ u, cost (v u)) + ε * Fintype.card U := by
  have hr := hc.rp
  have hd := hc.dp
  let W (u : U) := test (times d f u)
  have h₁ := (ht.disjoint.times d).test_bound hk hρ W
  rw [show ∑ u, cost (times d v u) = d^2 * ∑ u, cost (v u) by
    simp only [times_cost,Finset.mul_sum]] at h₁
  have hh : ∀ x, siteSq (times d f) x ≤ d^2 * L^2 := fun x => by
    rw [times_siteSq]
    exact mul_le_mul_of_nonneg_left (ht.localCost x) (by positivity)
  have h₂ := h.disturbance_error hρ.toDensity hh
  simp only [times_charge,← Finset.mul_sum,times_weight] at h₂
  have h₃ := signal_bound hρ.toDensity hd.le ht.probe ht.source
  have hp : 0 < r*d^2 := by positivity
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.err hp.le)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h₄
  have h₅ := mul_le_mul_of_nonneg_left ht.totalCost (show 0 ≤ 32*r*d^4*L^2 by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold W at *
  unfold disturbance at h₂
  linarith only [h₁, hD, mul_le_mul_of_nonneg_left h₂ hr.le, mul_le_mul_of_nonneg_left h₃ hr.le,
    h₄,h₅]

theorem sin_lo {t : ℝ} (h : |t| ≤ 1/2) : t^2/2 ≤ Real.sin t * t := by
  have he := mul_le_mul_of_nonneg_right (sin_error t) (abs_nonneg t)
  rw [← abs_mul,mul_assoc,← pow_succ] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  have hx : |t|^4 = t^2 * t^2 := by rw [show 4=2*2 by rfl,pow_mul,sq_abs,sq]
  rw [hx,abs_le] at he
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

def meanSquare (ρ : M X) (f : X → ℝ) := avg ρ (fun i => test f i ^ 2)

theorem coarse (h : Four g) (hk : Dom g r) (hρ : Available (exchange g) r D ρ) (hr : 0 < r)
    (hd : 0 ≤ d) (hv : Separate v) (hf : ∀ u i, |test (f u) i| ≤ 1/2)
    (he : ∀ u i, drive g (v u) i = test (f u) i) :
    d/2 * (∑ u, meanSquare ρ (f u)) ≤
      4 * weightSq f + d^2 * (∑ u, cost (v u)) + (D + Fintype.card U)/r := by
  have h₁ := (hv.times d).test_bound hk hρ (fun u => test (f u))
  rw [show ∑ u, cost (times d v u) = d^2 * ∑ u, cost (v u) by
    simp only [times_cost,Finset.mul_sum],mul_comm r,← le_div_iff₀ hr] at h₁
  have h₂ := h.disturbance_le hρ.toDensity f
  have h₃ : d/2 * (∑ u, meanSquare ρ (f u)) ≤
      read ρ (diagonal (signal g (fun u => test (f u)) (times d v))) := by
    unfold signal meanSquare
    rw [avg_read,avg_sum,Finset.mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← avg_mul]
    apply hρ.toDensity.le
    intro i
    simp only [times_drive,he]
    linarith only [mul_le_mul_of_nonneg_left (sin_lo (hf u i)) hd]
  unfold disturbance at h₂
  linarith

end Polar
end Half
