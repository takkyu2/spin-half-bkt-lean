module

public import Half.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaged parallel paths carry the uniform part of a coarse difference. -/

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

variable {P : Mesh U} {M₀ : X → Bool}


def walk (s : Equiv.Perm X) (n : ℕ) (w : X → ℝ) (x : X) :=
  ∑ i ∈ range n, w ((s^i).symm x)

omit [DecidableEq X] in
theorem walk_id (s : Equiv.Perm X) (n : ℕ) (w v : X → ℝ) :
    ∑ x, walk s n w x * (v x - v (s x)) =
      ∑ x, w x * (v x - v (s^[n] x)) := by
  simp only [walk,Finset.sum_mul]
  rw [sum_comm]
  have he (i : ℕ) :
      ∑ x, w ((s^i).symm x) * (v x - v (s x)) =
      ∑ x, w x * (v (s^[i] x) - v (s^[i+1] x)) := by
    rw [← Equiv.sum_comp (s^i) (fun x => w ((s^i).symm x) * (v x - v (s x)))]
    simp only [Equiv.symm_apply_apply]
    simp only [Equiv.Perm.coe_pow,Function.iterate_succ_apply']
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum,sum_range_sub' (fun i => v (s^[i] x))]
  rfl

omit [DecidableEq X] in
theorem walk_cost (s : Equiv.Perm X) (n : ℕ) (w : X → ℝ) :
    ∑ x, walk s n w x ^ 2 ≤ (n:ℝ)^2 * ∑ x, w x ^ 2 := by
  have hh (x : X) : walk s n w x ^ 2 ≤ n * ∑ i ∈ range n, w ((s^i).symm x)^2 := by
    simpa only [walk,one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => w ((s^i).symm x))
  apply (sum_le_sum (s := univ) fun x _ => hh x).trans
  rw [← Finset.mul_sum,sum_comm]
  have he (i : ℕ) : ∑ x, w ((s^i).symm x)^2 = ∑ x, w x ^2 :=
    Equiv.sum_comp (s^i).symm (fun x => w x ^2)
  simp only [he,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

def march (T : Mesh X) (b : Bool) (n : ℕ) (w : X → ℝ) (e : X × Bool) :=
  if b = e.2 then walk (T b) n w e.1 else 0

omit [DecidableEq X] in
theorem march_id (T : Mesh X) (b : Bool) (n : ℕ) (w : X → ℝ) (i : State X) :
    drive (links T) (march T b n w) i =
      ∑ x, w x * (spinValue x i - spinValue ((T b)^[n] x) i) := by
  rw [drive,over_edges]
  simp only [march,ite_mul,zero_mul,links,Bool.false_eq_true,↓reduceIte]
  rw [sum_eq_single b]
  · simp only [↓reduceIte]; exact walk_id (T b) n w (fun x => spinValue x i)
  · intro c _ hc
    simp [Ne.symm hc]
  simp

omit [DecidableEq X] in
theorem march_cost (T : Mesh X) (b : Bool) (n : ℕ) (w : X → ℝ) :
    ∑ e, march T b n w e ^2 ≤ (n:ℝ)^2 * ∑ x, w x ^2 := by
  rw [over_edges,sum_eq_single b]
  · simpa only [march,↓reduceIte] using walk_cost (T b) n w
  · intro c _ hc; simp [march,Ne.symm hc]
  simp

end Polar
end Half
