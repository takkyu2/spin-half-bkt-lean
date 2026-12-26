module

public import Half.Sensor
public import Half.CutPriceY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Reflected doubling of a coefficient profile. -/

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


def back (l : ℕ) : Equiv.Perm (ZMod l) := ⟨rev,rev,rev_rev,rev_rev⟩

def halfProfile (v : ZMod l → ℝ) (i : ZMod 2) (y : ZMod l) :=
  if i = 0 then v y else v (rev y)

def echo (v : ZMod l → ℝ) : ZMod (l*2) → ℝ :=
  (readSegments ℝ (show l*2=l*2 from rfl)).symm (halfProfile v)

theorem echo_at (v : ZMod l → ℝ) (i : ZMod 2) (y : ZMod l) :
    echo v (digits (show l*2=l*2 from rfl) (i,y)) = halfProfile v i y := by
  change readSegments ℝ (show l*2=l*2 from rfl) (echo v) i y = _
  rw [echo,Equiv.apply_symm_apply]

theorem echo_capped {v : ZMod l → ℝ} (h : Capped v c) : Capped (echo v) c := by
  intro y
  obtain ⟨⟨i,u⟩,rfl⟩ := (digits (show l*2=l*2 from rfl)).surjective y
  rw [echo_at,halfProfile]
  split <;> exact h _

theorem echo_power (v : ZMod l → ℝ) : power (echo v) = 2 * power v := by
  rw [power,← Equiv.sum_comp (digits (show l*2=l*2 from rfl)),Fintype.sum_prod_type]
  have he (i) : ∑ y, echo v (digits (show l*2=l*2 from rfl) (i,y)) ^ 2 = power v := by
    simp only [echo_at,halfProfile]
    by_cases hi : i = 0
    · simp [hi,power]
    simp only [hi,ite_false]
    exact Equiv.sum_comp (back l) (fun y => v y ^ 2)
  simp only [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_ofNat]

def Clean (w : ℕ) (v : ZMod l → ℝ) := ∀ y, ¬Inside w l y → v y = 0

omit [Fintype U] [Nonempty U] in
theorem cut_total (h : l = q*j) (i : ZMod j) (v : ZMod q → ℝ)
    (hv : Clean w v) (z : Panel a U w l) :
    A.total v (rowsAt h i z) = ∑ y, v y * A.read (digits h (i,y)) z := by
  apply sum_congr rfl
  intro y _
  by_cases hh : Inside w q y
  · rw [A.trim _ _ _ _ hh]
  simp [hv y hh]

omit [Fintype U] [Nonempty U] in
theorem twin_total (v : ZMod l → ℝ) (hv : Clean w v) :
    twin A.top (A.total v) = A.total (echo v) := by
  have hc : Clean w (fun y => v (rev y)) := by
    intro y hy
    apply hv
    intro h
    apply hy
    unfold Inside at *
    rw [rev_val] at h
    have := y.val_lt
    omega
  have hu (z : Panel a U w l) : A.total v (up A.top z) = A.total (fun y => v (rev y)) z := by
    refine Fintype.sum_equiv (back l) _ _ fun y => ?_
    change v y * _ = v (rev (rev y)) * A.read (rev y) z
    rw [rev_rev,A.even]
  funext z
  rw [twin,hu,A.cut_total _ _ _ hv,A.cut_total _ _ _ hc,total,
    ← Equiv.sum_comp (digits (show l*2=l*2 from rfl)),Fintype.sum_prod_type,
    ← Equiv.sum_comp (idx 2),Fin.sum_univ_two]
  have h₀ : idx 2 0 = 0 := rfl
  have h₁ : idx 2 1 = 1 := rfl
  simp only [h₀,h₁,echo_at,halfProfile,ite_true,one_ne_zero,ite_false]

end Sensor

end Sheet
end Half
