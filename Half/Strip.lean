module

public import Half.Test
public import Half.Aspect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy–Schwarz comparison for an arbitrary bounded-width Pauli-X observable. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix

variable {n p r s t : ℕ} {c : ℝ}

theorem reflect_herm {A : SpinMat 0 (Rect n p)} (h : Aᴴ = A) :
    (reflectOp n p A)ᴴ = reflectOp n p A := by
  apply (rename_ext (renameSites (Digit 0) (axisFold n p).reflection)
    (A := A) (B := (reflectOp n p A)ᴴ) ?_).symm
  intro i j
  rw [conjTranspose_apply,reflectOp,rename_apply]
  exact (congrArg (fun M => M i j) h).symm

theorem reflect_twice (A : SpinMat 0 (Rect n p)) :
    reflectOp n p (reflectOp n p A) = A := by
  apply rename_ext
  intro i j
  let e := renameSites (Digit 0) (axisFold n p).reflection
  have he (i : Spins 0 (Rect n p)) : e (e i) = i := by
    funext z
    change i ((axisFold n p).r ((axisFold n p).r z)) = _
    rw [Fold.inv]
  have hh := rename_apply (K := ℂ) e A (e i) (e j)
  rw [he,he] at hh
  exact hh

theorem obs_reflect (c : ℝ) (A : SpinMat 0 (Rect n p)) :
    obs c (gridNet n p) A = obs c (gridNet n p) (reflectOp n p A) :=
  (flip_match n p).observe c A

theorem reflect_le {A : SpinMat 0 (Rect n p)} (ha : Aᴴ = A) (c : ℝ) :
    obs c (gridNet n p) (A * reflectOp n p A) ≤ obs c (gridNet n p) (A*A) := by
  have h₁ := obs_reflect c (A*A)
  have h₂ := obs_reflect c (A*reflectOp n p A)
  rw [map_mul] at h₁
  rw [map_mul,reflect_twice] at h₂
  have ht := thermal_sq (boxGen_star 0 c n p) (A - reflectOp n p A)
  rw [conjTranspose_sub,ha,reflect_herm ha] at ht
  unfold obs energy at h₁ h₂ ⊢
  unfold boxGen at ht
  simp only [sub_mul,mul_sub,trace_sub,Complex.sub_re] at ht
  linarith only [h₁,h₂,ht]

theorem hs_blank (hc : 0 ≤ c) (ht : side t = 2*r) (p : ℕ) :
    Tendsto (fun k => hs (TM 0 p k c 0 ^ r)) atTop (𝓝 (freeZ 0 c t p)) := by
  have h := tm_real_limit hc 0 t p 0
  rw [ht,two_mul] at h
  exact h.congr' (Eventually.of_forall fun k => by
    dsimp only
    rw [hs_trace,((tm_star 0 p k c 0).pow r).eq,pow_add])

namespace Test
variable {I : Type} [Fintype I] (F : Test I)

theorem blank_compare (hc : 0 ≤ c) (hr : side s = 2*r) (hn : r ≤ side n)
    (ht : side t = 2*(side n-r)) (h : F.within r) (p : ℕ) :
    (F.mean c n p * freeZ 0 c n p)^2 ≤
      (F.sqr.mean c s p * freeZ 0 c s p) * freeZ 0 c t p := by
  have hx := ((F.hs_limit hc hr h p).mul (hs_blank hc ht p))
  refine le_trans (le_of_tendsto_of_tendsto' ((F.cut_limit hc hn h p).pow 2) hx ?_) ?_
  · intro k
    exact (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans (trace_cs _ _)
  rw [F.sqr.mean_eq,F.value_sqr]
  exact mul_le_mul_of_nonneg_right (reflect_le (F.star_value ..) _) (freeZ_pos ..).le

theorem strip_bound (hc : 0 ≤ c) (hr : side s = 2*r) (h₀ : side s ≤ side n)
    (hn : side n ≤ 4*side s) (hp : side p ≤ 4*side s) (h : F.within r) :
    F.mean c n p ^ 2 ≤ areaCost c ^ 7 * F.sqr.mean c s p := by
  let t := 2*(side n-r)-4
  have hs : 4 ≤ side s := by unfold side; omega
  have ht : side t = 2*(side n-r) := by dsimp [t,side] at *; omega
  have hx := F.blank_compare hc hr (by omega : r ≤ side n) ht h p
  have he := strip_ratio hc hp (show Even (side s) by rw [hr]; exact even_two_mul _)
    h₀ hn (show side s + side t = 2*side n by omega)
  have hu := mul_le_mul_of_nonneg_left he (F.mean_nonneg c s p)
  apply le_of_mul_le_mul_right _ (pow_pos (freeZ_pos 0 c n p) 2)
  linarith only [hx,hu]

end Test
end Half
