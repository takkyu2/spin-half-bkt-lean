module

public import Half.Parent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Energy estimate for the nonlinear angular pairing on one generation. -/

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

namespace Box

local notation "Sites" => Modes.R

variable [NeZero n] [NeZero p] {Ω : Type} [Fintype Ω] {P : Mass Ω}
  (h : m = q*n) (k' : l = q*p) {C V : ℝ}


abbrev Map := (Bool → ℝ) → ℝ
abbrev Field (m l : ℕ) := Bool → Sites m l → ℝ

structure Smooth (φ : Map) : Prop where
  bound : ∀ u, |φ u| ≤ 10^20
  regular : ∀ u v, (φ u-φ v)^2 ≤ 10^10 * ∑ b, (u b-v b)^2

def pair (φ : Map) (T : Sites m l → ℝ) (F : Field m l) :=
  ∑ x, T x * φ (fun b => F b x)

def level (φ : Map) (T : Sites m l → ℝ) (F : Field m l) :=
  pair φ (total h k' T) (fun b => mean h k' (F b))

def slopes (F : Field m l) := ∑ b, ∑ d : Bool, power (diff d (F b))

variable {u v y : ℝ} {φ : Map}

theorem mixed (hs : Smooth φ) (hu : 0 ≤ u) (hv : 0 < v) (hy : 0 < y)
    (hc : 10^10 ≤ 4*y^2*u*v) (T : ℝ) (X Y : Bool → ℝ) :
    T*φ X ≤ T*φ Y + y*(u*T^2 + v * ∑ b, (X b-Y b)^2) := by
  have hh : 0 ≤ ∑ b, (X b-Y b)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he := (hs.regular X Y).trans (mul_le_mul_of_nonneg_right hc hh)
  have ht := sq_nonneg (2*y*u*T-(φ X-φ Y))
  rcases hu.eq_or_lt with h|h
  · subst u
    have hx : φ X = φ Y := by nlinarith
    rw [hx]
    exact le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*y*u)
  linarith only [he,ht]

theorem cluster (h : m = 2*n) (g : l = 2*p) (hs : Smooth φ)
    (hu : 0 ≤ u) (hv : 0 < v) (hy : 0 < y)
    (hc : 10^10 ≤ 4*y^2*u*v) (T : Sites m l → ℝ) (F : Field m l)
    (x : Sites n p) :
    total h g (fun i => T i * φ (fun b => F b i)) x ≤
      total h g T x * φ (fun b => mean h g (F b) x) +
      y * (u * total h g (fun i => T i ^2) x +
        v * (∑ b, total h g (fun i => diff false (F b) i ^2 + diff true (F b) i ^2) x)) := by
  unfold total
  refine le_trans (sum_le_sum fun i _ => mixed hs hu hv hy hc (T (cell h g x i))
    (fun b => F b (cell h g x i)) (fun b => mean h g (F b) x)) ?_
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,sum_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => local_variance h g (F b) x) hv.le)) hy.le)

theorem paired (h : m = 2*n) (g : l = 2*p) (hs : Smooth φ)
    (hu : 0 ≤ u) (hv : 0 < v) (hy : 0 < y)
    (hc : 10^10 ≤ 4*y^2*u*v) (T : Sites m l → ℝ) (F : Field m l) :
    pair φ T F ≤ level h g φ T F + y * (u * power T + v * slopes F) := by
  rw [pair,← total_sum h g]
  refine le_trans (sum_le_sum fun x _ => cluster h g hs hu hv hy hc T F x) ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,total_sum,
    ← Finset.mul_sum,sum_comm (s:=univ (α:=Sites n p)) (t:=univ (α:=Bool))]
  simp only [total_sum,sum_add_distrib,slopes,Fintype.sum_bool,power,level,pair]
  exact le_of_eq (by ring)

end Box

end Sheet
end Half
