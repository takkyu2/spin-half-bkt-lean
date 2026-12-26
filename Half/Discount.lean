module

public import Half.Play
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Select a tilted state from a lower bound on its thermal probability. -/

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


variable {A B F ρ K : Mat I ℝ} {d w D : ℝ}

def post (K F : Mat I ℝ) (r : ℝ) := normalize (sandwich F (exp (r • K)))
def prob (K F : Mat I ℝ) (r : ℝ) := (sandwich F (exp (r • K))).trace / (exp (r • K)).trace

theorem attach {T L : E → Mat I ℝ} (h : Play K r T L) (F : Mat I ℝ) :
    (∑ e, (T e * F)ᵀ * (T e * F)) = Fᵀ * F ∧
    gain (fun e => T e * F) L = Fᵀ * gain T L * F := by
  constructor
  · simp only [transpose_mul,Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc,← Finset.sum_mul]
    rw [show ∑ e, Fᵀ * (T e)ᵀ * T e = Fᵀ * ∑ e, (T e)ᵀ * T e by
      simp only [Finset.mul_sum,Matrix.mul_assoc],h.1,mul_one]
  simp only [gain,transpose_mul,Finset.sum_mul,Finset.mul_sum,Matrix.mul_assoc]

theorem available [Nonempty I] (h : K.IsSymm) (hr : 0 ≤ r) (hf : Small F)
    (hp : Real.exp (-w) ≤ prob K F r)
    (hd : penalty K F r ≤ d * (sandwich F (exp (r • K))).trace) :
    Available K r (r*d+w) (post K F r) := by
  let P := exp (r • K)
  let Q := sandwich F P
  have z : 0 < P.trace := exp_pos (h.smul r)
  have hh : Real.exp (-w) * P.trace ≤ Q.trace := (le_div_iff₀ z).mp hp
  have hq : 0 < Q.trace := lt_of_lt_of_le (by positivity) hh
  refine ⟨density ((Square.thermal (h.smul r)).sand F) hq,?_⟩
  intro U _ _ T L ht
  let t := -w - Real.log (Fintype.card U)
  have hs := totalized h (r := r) (fun e => T e * F) L
    (fun i => (ht.2.1 i).mul hf) ht.2.2.1 ht.2.2.2 t
  obtain ⟨a,b⟩ := attach ht F
  have hx : read P (Fᵀ * F) = Q.trace := (sand_tr F P).symm
  have he : (Fintype.card U : ℝ) * (Real.exp t * P.trace) = Real.exp (-w) * P.trace := by
    rw [← mul_assoc,show Real.exp t = Real.exp (-w) / Fintype.card U by
      unfold t; rw [Real.exp_sub,Real.exp_log (by positivity)]]
    field_simp
  change r * (read P (gain (fun e => T e * F) L) -
    read P ((∑ e, (T e * F)ᵀ * (T e * F)) * K)) +
    (1+t)*read P (∑ e, (T e * F)ᵀ * (T e * F)) ≤ _ at hs
  rw [a,b,hx,← read_sand,he] at hs
  change read P (Fᵀ * F * K) - read Q K ≤ d * Q.trace at hd
  change r * (read (normalize Q) _ - read (normalize Q) _) ≤ _
  rw [read_norm,read_norm,← sub_div,← mul_div_assoc,div_le_iff₀ hq]
  unfold t at hs
  change r * (read Q (gain T L) - read P (Fᵀ*F*K)) + _ ≤ _ at hs
  linarith only [hs,hh,mul_le_mul_of_nonneg_left hd hr]

theorem orth_sand (A : Mat I ℝ) (h : Aᵀ * A = 1) (k : Density ρ) :
    Density (sandwich A ρ) :=
  ⟨k.pos.sand _,by rw [sand_tr,h,mul_one,k.norm]⟩

theorem Available.rotate (h : Available K r D ρ) {A : Mat I ℝ}
    (h₁ : Aᵀ*A = 1) (h₂ : A*Aᵀ = 1) (h₃ : Aᵀ*K*A = K) :
    Available K r D (sandwich A ρ) := by
  refine ⟨orth_sand A h₁ h.toDensity,?_⟩
  intro U _ _ T L ht
  obtain ⟨a,b⟩ := attach ht A
  have hk : Play K r (fun e => T e * A) L :=
    ⟨a.trans h₁,fun i => (ht.2.1 i).mul (small_orth h₂),ht.2.2⟩
  rw [read_sand,read_sand,h₃,← b]
  exact h.le hk

end Polar
end Half
