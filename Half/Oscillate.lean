module

public import Half.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact endpoint identity for oscillatory powers, retaining both signs of each eigenvalue. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


def kernel (a b : ℝ) (N i : ℕ) := a^(i-1) * b^(N-1-i)
def den (a b q : ℝ) := a^2 + b^2 - 2*a*b*Real.cos q
def left (a b q : ℝ) (i : ℕ) := b^2 * cs q i - a*b * cs q (i-1)
def right (a b q : ℝ) (i : ℕ) := a^2 * cs q i - a*b * cs q (i+1)

theorem rec_cos (q : ℝ) (hi : 1 ≤ i) : cs q (i-1) + cs q (i+1) =
    2 * Real.cos q * cs q i := by
  rw [cs,cs,cs,Nat.cast_sub hi,Nat.cast_add,Nat.cast_one,mul_sub,mul_add,mul_one,
    Real.cos_sub,Real.cos_add]
  ring

theorem endpoints (a b q : ℝ) (hi : 1 ≤ i) :
    den a b q * cs q i = left a b q i + right a b q i := by
  unfold den left right
  linarith only [congrArg (fun z => (a*b)*z) (rec_cos q hi)]

theorem cancel (a b q : ℝ) (hi : 1 ≤ i) (hn : i+1 < N) :
    right a b q i * kernel a b N i + left a b q (i+1) * kernel a b N (i+1) = 0 := by
  rw [kernel,kernel,right,left,Nat.add_sub_cancel,
    show N-1-i=N-1-(i+1)+1 by omega,pow_succ b,
    show a^i=a^(i-1)*a by rw [← pow_succ,Nat.sub_add_cancel hi]]
  ring

theorem finite_sum (a b q : ℝ) (hl : 1 ≤ l) (hu : l ≤ u) (hn : u < N) :
    den a b q * ∑ i ∈ Ico l (u+1), cs q i * kernel a b N i =
    left a b q l * kernel a b N l + right a b q u * kernel a b N u := by
  induction u,hu using Nat.le_induction with
  | base =>
    rw [sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add,← mul_assoc,endpoints a b q hl,add_mul]
  | succ u hu ih =>
    rw [sum_Ico_succ_top (by omega),mul_add,ih (by omega),
      ← mul_assoc (den a b q),endpoints a b q (show 1 ≤ u+1 by omega)]
    linarith only [cancel a b q (hl.trans hu) hn]

theorem full_sum (a b : ℝ) (hq : allowed n q) :
    den a b q * ∑ i ∈ Ico 1 (side n), cs q i * kernel a b (side n) i =
    Real.cos q * (a^(side n)+b^(side n)) -
      (a*b^(side n-1)+b*a^(side n-1)) := by
  have hn : 4 ≤ side n := by unfold side; omega
  have he := finite_sum a b q (by decide : 1 ≤ 1) (show 1 ≤ side n-1 by omega)
    (show side n-1 < side n by omega)
  have h₀ : cs q (side n) = 1 := by simpa [cs] using cs_mirror hq (Nat.zero_le _)
  rw [Nat.sub_add_cancel (by omega),left,right,Nat.sub_add_cancel (by omega),h₀,
    cs_mirror hq (by omega)] at he
  simp only [kernel,Nat.sub_self,cs,Nat.cast_one,Nat.cast_zero,mul_zero,mul_one,
    Real.cos_zero,pow_zero,one_mul] at he
  unfold cs kernel
  rw [he]
  have hp (x : ℝ) : x^side n = x^(side n-1-1)*x*x ∧ x^(side n-1) = x^(side n-1-1)*x := by
    rw [← pow_succ,← pow_succ,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact ⟨rfl,rfl⟩
  rw [(hp a).1,(hp b).1,(hp a).2,(hp b).2]
  ring

end Wave

end Clock
end Half
