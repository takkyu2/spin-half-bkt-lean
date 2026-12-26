module

public import Half.Improve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Rayleigh moments under a positive power and an arbitrary change of test vector. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}

variable {L Q D : Mat I ℝ}


theorem jensen (ht : Polar.Square T) (hw : 0 < size w) (n : ℕ) :
    (read w T w / size w)^n ≤ read w (T^n) w / size w := by
  let f := frame ht.symm
  let p (i : I) := (f.vec i ⬝ᵥ w)^2 / size w
  have he : ∑ i, p i = 1 := by
    rw [show p = fun i => (f.vec i ⬝ᵥ w)^2 / size w from rfl,← Finset.sum_div,
      f.expand,div_self hw.ne']
  have hx (m : ℕ) : read w (T^m) w / size w = ∑ i, p i • f.eig i ^ m := by
    rw [f.ray,Finset.sum_div]
    simp only [p,smul_eq_mul,div_mul_eq_mul_div]
  have hy := hx 1
  simp only [pow_one] at hy
  rw [hx,hy]
  exact (convexOn_pow n).map_sum_le (fun _ _ => by unfold p; positivity) he
    (fun i _ => f.positive ht i)

theorem square_pow (ht : Polar.Square T) (n : ℕ) : Polar.Square (T^n) := by
  rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · exact ⟨T^m,by rw [(ht.symm.pow m).eq,pow_add]⟩
  have hh := ht.sand (T^m)
  rw [Polar.sandwich,(ht.symm.pow m).eq,← pow_succ,← pow_add,show m+1+m=2*m+1 by omega] at hh
  exact hh

theorem basis_sum (f : Frame T) (A : Mat I ℝ) :
    ∑ i, read (f.vec i) A (f.vec i) = A.trace := by
  simpa only [pow_zero,one_mul] using (f.tr_mul 0 A).symm

omit [DecidableEq I] in
theorem compose (A B : Mat I ℝ) (w : I → ℝ) :
    read (Aᵀ *ᵥ w) B (Aᵀ *ᵥ w) = read w (A*B*Aᵀ) w := by
  simp only [read,← mulVec_mulVec]
  rw [dotProduct_mulVec w,← mulVec_transpose]

theorem weighted (h : Bdd A c) (hc : 0 < c) (ht : Polar.Square T) :
    (A*T*Aᵀ).trace ≤ c^2 * T.trace := by
  let f := frame ht.symm
  rw [trace_mul_cycle,trace_mul_comm,← pow_one T,f.tr_mul,f.tr,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_one,mul_comm (c^2)]
  apply mul_le_mul_of_nonneg_left _ (f.positive ht i)
  have hh := h.image hc (f.vec i)
  rw [f.unit,mul_one] at hh
  have ht := length Aᵀ (f.vec i)
  rw [transpose_transpose] at ht
  exact ht.symm.le.trans hh

omit [DecidableEq I] in
theorem square_plus (ht : Polar.Square T) (w z : I → ℝ) :
    read ((1/2:ℝ) • (w+z)) T ((1/2:ℝ) • (w+z)) ≤ (read w T w + read z T z)/2 := by
  have hh := square_nn ht (w-z)
  simp only [read,mulVec_sub,mulVec_smul,mulVec_add,sub_dotProduct,add_dotProduct,
    dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hh ⊢
  linarith only [hh]

end Form
end Half
