module

public import Half.OneStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same aligned partition, either directly or in two stages. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}


theorem digits_assoc (h : n = p*l) (k : p = a*m) (f : n = a*(m*l))
    (u : ZMod l) (v : ZMod m) (x : ZMod a) :
    digits h (u,digits k (v,x)) = digits f (digits (rfl : m*l = m*l) (u,v),x) := by
  rw [digits_def,digits_def f]
  have hx : (digits k (v,x)).val = a*v.val+x.val := pack_val k _
  have hy : (digits (rfl : m*l = m*l) (u,v)).val = m*u.val+v.val := pack_val rfl _
  rw [hx,hy]
  congr 1
  rw [k]
  ring

omit [DecidableEq X] [Fintype X] in
theorem sub_comp (h : n = p*l) (k : p = a*m) (f : n = a*(m*l)) (j : G n ↪ X)
    (u : G l) (v : G m) :
    sub k (sub h j u) v = sub f j (cell (rfl : m*l = m*l) rfl u v) := by
  ext x
  change j (cell h h u (cell k k v x)) = j (cell f f (cell rfl rfl u v) x)
  simp only [cell_def,digits_assoc h k f]

theorem order_comp (h : n = p*l) (k : p = a*m) (f : n = a*(m*l)) (J : U → G n ↪ X) (ρ : M X) :
    orderSq (refineBy k (refineBy h J)) ρ = orderSq (refineBy f J) ρ := by
  unfold orderSq refineBy
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [tiling_sum (rfl : m*l = m*l) (rfl : m*l = m*l)]
  simp only [sub_comp h k f]

omit [DecidableEq X] [Fintype X] in
theorem sub_one (j : G n ↪ X) (z : G 1) : sub (Nat.mul_one n).symm j z = j := by
  ext x
  change j (cell _ _ z x) = j x
  have ha := ZMod.val_lt z.1
  have hb := ZMod.val_lt z.2
  simp [cell_def,digits_def,show z.1.val = 0 by omega,show z.2.val = 0 by omega]

theorem order_id (J : U → G n ↪ X) (ρ : M X) :
    orderSq (refineBy (Nat.mul_one n).symm J) ρ = orderSq J ρ := by
  simp only [orderSq,refineBy,Fintype.sum_prod_type,sub_one,sum_const,card_univ,Modes.card,
    one_pow,one_smul]

end Polar
end Half
