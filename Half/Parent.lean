module

public import Half.BoxMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Two-by-two aggregation and the variance of the four children. -/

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


theorem four_sum (f : G 2 → ℝ) :
    ∑ i, f i = f (0,0) + f (0,1) + (f (1,0) + f (1,1)) := by
  have he (v : ZMod 2 → ℝ) : ∑ i, v i = v 0 + v 1 := by
    rw [← Equiv.sum_comp (idx 2),Fin.sum_univ_two]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [he]

theorem variance (a b c d : ℝ) :
    let v := (a+b+(c+d))/4
    (a-v)^2+(b-v)^2+((c-v)^2+(d-v)^2) ≤
      (a-b)^2+(c-d)^2+(a-c)^2+(b-d)^2 := by
  dsimp
  nlinarith [sq_nonneg (a-b-c+d),sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (d-b),sq_nonneg (d-c)]

theorem local_variance (h : m = 2*n) (g : l = 2*p) (f : Sites m l → ℝ)
    (u : Sites n p) :
    ∑ y, (f (cell h g u y)-mean h g f u)^2 ≤
    ∑ y, (diff false f (cell h g u y)^2 + diff true f (cell h g u y)^2) := by
  let x := cell h g u
  have e₁ : x (0,0) + dir false = x (1,0) := (inside_step h g u
    (y:=(0,0)) (b:=false) (by change 0+1 < 2; decide)).symm.trans (by rfl)
  have e₂ : x (0,1) + dir false = x (1,1) := (inside_step h g u
    (y:=(0,1)) (b:=false) (by change 0+1 < 2; decide)).symm.trans (by rfl)
  have e₃ : x (0,0) + dir true = x (0,1) := (inside_step h g u
    (y:=(0,0)) (b:=true) (by change 0+1 < 2; decide)).symm.trans (by rfl)
  have e₄ : x (1,0) + dir true = x (1,1) := (inside_step h g u
    (y:=(1,0)) (b:=true) (by change 0+1 < 2; decide)).symm.trans (by rfl)
  have hh : mean h g f u = (f (x (0,0))+f (x (0,1))+(f (x (1,0))+f (x (1,1))))/4 := by
    rw [mean,total,four_sum,Nat.cast_ofNat]
    unfold x; ring
  rw [hh,four_sum,four_sum]
  refine le_trans (variance (f (x (0,0))) (f (x (0,1))) (f (x (1,0))) (f (x (1,1)))) ?_
  dsimp only [x] at *
  simp only [diff,e₁,e₂,e₃,e₄]
  have ha := sq_nonneg (diff false f (cell h g u (1,0)))
  have hb := sq_nonneg (diff true f (cell h g u (0,1)))
  have hc := sq_nonneg (diff false f (cell h g u (1,1)))
  have hd := sq_nonneg (diff true f (cell h g u (1,1)))
  unfold diff at ha hb hc hd
  linarith only [ha,hb,hc,hd]

theorem coarse_total (h : m = (q*2)*n) (g : l = (q*2)*p)
    (u : m = q*(2*n)) (v : l = q*(2*p)) (f : Sites m l → ℝ) (z : Sites n p) :
    total h g f z = total (q:=2) rfl rfl (total u v f) z := by
  rw [total,tiling_sum (show q*2=q*2 from rfl) (show q*2=q*2 from rfl)]
  simp only [total,cell_def,digits_assoc h (show q*2=q*2 from rfl) u,
    digits_assoc g (show q*2=q*2 from rfl) v]

theorem coarse_mean (h : m = (q*2)*n) (g : l = (q*2)*p)
    (u : m = q*(2*n)) (v : l = q*(2*p)) (f : Sites m l → ℝ) (z : Sites n p) :
    mean h g f z = mean (q:=2) rfl rfl (mean u v f) z := by
  rw [mean,coarse_total h g u v]
  simp only [mean,total,← Finset.mul_sum,Nat.cast_mul,Nat.cast_ofNat,mul_inv,mul_pow]
  ring

end Box

end Sheet
end Half
