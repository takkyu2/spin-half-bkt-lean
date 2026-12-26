module

public import Half.Dyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! From one anchor to all higher dyadic periods and to arbitrary outer boundaries. -/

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

namespace Sensor

variable (A : Sensor a w U)


variable {W : ℕ} [NeZero W]
variable {b D H y : ℝ}

structure Long (hr : Ready r a) (W q : ℕ) [NeZero W] (b D : ℝ) : Prop where
  dyad : Dyad q
  all : ∀ l : ℕ, ∀ [NeZero l], Dyad l → q*2 ≤ l → A.Short hr W l b D
  edge : ∀ {p l : ℕ} [NeZero l] (g : a*l ≤ side p), Dyad l → q ≤ l → 2*(a*l) ≤ side p →
    ∀ v : ZMod l → ℝ, Clean W v → Lid W v b →
    (kit hr g w U).costs (A.total v) (D*power v)

theorem seal_window (hG : w ≤ W) (hw : W ≤ l) (hh : 2*(a*l) ≤ side p)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hH : 0 < H) (hs : 1 ≤ H*b^2)
    (h₁ : d ≤ H) (hy : 0 ≤ y) (hy' : y ≤ 1/10^6)
    (hf : 8*r*w/l ≤ y^3) (hc : A.Short hr W (l*2) b d)
    (v : ZMod l → ℝ) (he : Clean W v) (hv : Lid W v b) :
    (kit hr g w U).costs (A.total v) ((d+10^5*y*H)*power v) := by
  apply A.smooth hr g hw hd hb hH hs h₁ hy hy' hv
  intro u hu
  have hm : Clean W (u • v) := fun i h => by simp [he i h]
  have ht := hc _ (hu.echo hm)
  rw [← A.twin_total _ (clean_of hG hm),echo_power] at ht
  exact border_price hr g hh A.commute _ ht (by linarith)

theorem launch (hG : w ≤ W) (hr₁ : 1 ≤ r) (hq : Dyad q)
    (hb : 0 ≤ b) (hH : 0 < H) (hb' : 1 ≤ H*b^2) (hD : D ≤ H)
    (hy : 0 ≤ y) (hy' : y ≤ 1/10^6) (h₁ : 10^8*y*H ≤ D)
    (hf : 8*(r*w+W)/q ≤ y^3) (hc : A.Short hr W (q*2) (2*b) (D/2)) :
    A.Long hr W q b (2*D) := by
  have hd : 0 ≤ D := (by positivity : 0 ≤ 10^8*y*H).trans h₁
  have hs : D/2 ≤ pay D H y := by unfold pay; linarith
  have hg : ∀ l : ℕ, ∀ [NeZero l], Dyad l → q*2 ≤ l → A.Short hr W l b D := by
    intro l _ hl he
    obtain ⟨i,hi⟩ := (hq.mul Dyad.two).part hl he
    rw [mul_right_comm] at hi
    subst l
    apply A.climb hr hG hr₁ q hb hH hb' hD hy hy'
      (le_trans (by positivity) hs) hf _ i
    intro v hv
    exact (hc v (fun i => (hv i).trans (by unfold room; nlinarith))).mono
      (mul_le_mul_of_nonneg_right hs (power_nn _))
  refine ⟨hq,fun l _ hl he v hv => (hg l hl he v hv).mono
    (mul_le_mul_of_nonneg_right (by linarith) (power_nn v)),?_⟩
  intro p l _ g hl hq' hh v he hv
  have ht := hg _ (hl.mul Dyad.two) (by omega)
  have hu : 8*r*w/l ≤ y^3 := by
    exact le_trans (b:=8*(r*w+W)/q) (by
      have := hr.nn
      have := hq.real
      gcongr ?_ / ?_
      linarith [Nat.cast_nonneg (α:=ℝ) W]
      exact_mod_cast hq') hf
  have hw := (fee_survive (r:=1) (w:=W) (q:=q) le_rfl hy hy' (by
    apply le_trans _ hf
    have : 0 ≤ r := by linarith
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg this (Nat.cast_nonneg (α:=ℝ) w)]) (by positivity))).2
  exact (A.seal_window hr g hG (by omega) hh hd hb hH hb' hD hy hy' hu ht v he hv).mono
    (mul_le_mul_of_nonneg_right (by linarith) (power_nn v))

end Sensor

end Sheet
end Half
