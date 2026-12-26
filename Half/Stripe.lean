module

public import Half.CycleTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Conservation across a consecutive stripe with no residual charges and a uniform test supported there. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


open Scene (reach)
variable {p : ℕ} {q : ℝ}


variable (z : Photo a K m l)

theorem circuit_next (hz : ¬broken n z) (y : ℕ)
    (hy : reach n+1 ≤ y) (ht : y+(reach n+1) < l) :
    circuit n z (y+1) = circuit n z y := by
  let F (x : ℕ) := (spiral true z).corrected n true (x,y)
  have hp : F 0 = F m := by
    have he : project m l ((m:ℤ),0) = 0 := by simp [project]
    simpa only [F,Nat.cast_zero,Prod.mk_add_mk,zero_add,add_zero] using
      (spiral_period true z he).corrected_eq n true (0,y)
  have he (x : ℕ) :
      (spiral true z).corrected n false (x,↑(y+1:ℕ)) -
      (spiral true z).corrected n false (x,y) = F (x+1) - F x := by
    have hc := (spiral true z).curl_corrected n (x,y)
    rw [no_fault z hz _ _ hy ht] at hc
    simp only [F,curl,e,axis,Bool.false_eq_true,↓reduceIte,Prod.mk_add_mk,add_zero,
      Nat.cast_add,Nat.cast_one,Int.cast_zero,mul_zero] at *
    linarith
  rw [← sub_eq_zero,circuit,circuit,← sum_sub_distrib]
  simp only [he,sum_range_sub,hp,sub_self]

theorem circuit_constant (hz : ¬broken n z) (h : reach n+1 ≤ l/4)
    {y : ℕ} (hy : l/4 ≤ y) (ht : y < l/2) :
    circuit n z y = circuit n z (l/4) := by
  induction y,hy using Nat.le_induction with
  | base => rfl
  | succ y hy ih => rw [circuit_next z hz y (by omega) (by omega),ih (by omega)]

def stripe (q : ℝ) (y : ZMod l) :=
  if l/4 ≤ y.val ∧ y.val < l/2 then q else 0

omit [NeZero l] in
theorem stripe_cap (q : ℝ) : Capped (stripe q : ZMod l → ℝ) |q| := by
  intro y; unfold stripe; split; exact le_rfl; rw [abs_zero]; exact abs_nonneg _

omit [NeZero w] in
theorem stripe_clean (q : ℝ) (h : w ≤ l/4) : Sensor.Clean w (stripe q : ZMod l → ℝ) := by
  intro y hy
  unfold stripe Inside at *
  rw [ite_eq_right (by omega : ¬(l/4 ≤ y.val ∧ y.val < l/2))]

theorem stripe_power (q : ℝ) : power (stripe q : ZMod l → ℝ) ≤ l*q^2 := by
  apply le_trans (sum_le_sum (g:=fun _ => q ^ 2) fun y _ => ?_)
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold stripe
  split; exact le_rfl; simpa using sq_nonneg q


end Vortex

end Sheet
end Half
