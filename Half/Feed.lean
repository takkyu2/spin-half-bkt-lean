module

public import Half.Tap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Outcome-dependent fields with disjoint edge supports. -/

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

variable {U : Type} [Fintype U]


def Separate (v : U → E → ℝ) := ∀ e i j, i ≠ j → v i e * v j e = 0

def feed (v : U → E → ℝ) (ξ : State U) (e : E) := ∑ u, sign (ξ u) * v u e

variable {v : U → E → ℝ}

theorem Separate.cost_eq (h : Separate v) (ξ : State U) :
    cost (feed v ξ) = ∑ u, cost (v u) := by
  classical
  simp only [cost,← Finset.sum_div]
  rw [sum_comm (f := fun u e => v u e ^2)]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [feed,sq,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,sum_eq_single u]
  · have hs : sign (ξ u)^2 = 1 := val_sq u ξ
    rw [← sq,mul_pow,hs,one_mul]
  · intro j _ hj
    rw [mul_mul_mul_comm,h e u j hj.symm,mul_zero]
  simp

omit [Fintype X] [DecidableEq X] in
theorem drive_feed (g : Net E X) (v : U → E → ℝ) (ξ : State U) (i : State X) :
    drive g (feed v ξ) i = ∑ u, sign (ξ u) * drive g (v u) i := by
  simp only [drive,feed,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

theorem gain_d (W : U → I → ℝ) (f : State U → I → ℝ) :
    gain (probe W) (fun ξ => diagonal (f ξ)) =
      diagonal (fun i => ∑ ξ, f ξ i * (tap (fun u => W u i) ξ * tap (fun u => W u i) ξ)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [gain,Matrix.sum_apply,probe,diagonal_transpose,diagonal_mul_diagonal,
      diagonal_apply_eq]
    exact sum_congr rfl fun _ _ => by ring
  simp [gain,Matrix.sum_apply,probe,he]

def signal (g : Net E X) (W : U → State X → ℝ) (v : U → E → ℝ) (i : State X) :=
  ∑ u, Real.sin (W u i) * drive g (v u) i

theorem gain_signal (g : Net E X) (W : U → State X → ℝ) (v : U → E → ℝ) :
    gain (probe W) (fun ξ => linear g (feed v ξ)) = diagonal (signal g W v) := by
  simp only [linear_diag,gain_d]
  congr 1
  funext i
  simp only [drive_feed,signal,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← tap_signal (fun u => W u i) u,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def noise (W : U → I → ℝ) (A : Mat I ℝ) := A - gain (probe W) (fun _ => A)

theorem Separate.gain_raw (h : Separate v) (g : Net E X) (W : U → State X → ℝ) :
    gain (probe W) (fun ξ => raw g (feed v ξ)) - exchange g =
      diagonal (signal g W v) - noise W (exchange g) - (∑ u, cost (v u)) • (1:M X) := by
  rw [noise,← gain_signal]
  have he := probe_sum W
  simp only [gain,raw_split,h.cost_eq,mul_sub,mul_add,sub_mul,add_mul,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,he]
  abel

theorem Separate.test_bound {g : Net E X} {D : ℝ} {ρ : M X} (h : Separate v)
    (hk : Dom g r) (hρ : Available (exchange g) r D ρ) (W : U → State X → ℝ) :
    r * (read ρ (diagonal (signal g W v)) - read ρ (noise W (exchange g)) -
      ∑ u, cost (v u)) ≤ D + Fintype.card U := by
  have hp : Play (exchange g) r (probe W) (fun ξ => raw g (feed v ξ)) :=
    ⟨probe_sum W,probe_small _,fun _ => raw_symm ..,fun _ => hk _⟩
  have hh := hρ.le hp
  rw [← read_sub,h.gain_raw,read_sub,read_sub,read_smul,hρ.toDensity.one,mul_one] at hh
  refine hh.trans (add_le_add_right ?_ _)
  change Real.log (Fintype.card (U → Bool)) ≤ _
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  apply mul_le_of_le_one_right (by positivity)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end Polar
end Half
