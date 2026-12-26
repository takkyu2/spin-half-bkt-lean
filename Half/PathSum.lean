module

public import Half.Pin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact joint weights of two cut sequences, with the second path frozen. -/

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

namespace Cut

variable {l m b g d h i j : ℕ}


theorem freeze (c : ℝ) (H : List (Ribbon p k) → List (Ribbon p k) → ℝ)
    (l g m d : ℕ) :
    sumPaths (l+g+m+d) c (fun w => H (clip 0 l w) (clip (l+g) m w)) =
      ∑ v : Fin m → Ribbon p k,
        sumPaths l c (fun u => H u (List.ofFn v)) * bare p k c ^ g *
          path c (List.ofFn v) * bare p k c ^ d := by
  have ht : sumPaths (l+g+m+d) c (fun w => H (clip 0 l w) (clip (l+g) m w)) =
      sumPaths (l+g+m) c (fun w => H (clip 0 l w) (clip (l+g) m w)) * bare p k c ^ d := by
    rw [← all_paths]
    refine glue c fun u v hu _ => ?_
    simp only [mul_one,clip,List.drop_zero]
    rw [List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]
  rw [ht,← Finset.sum_mul]
  congr 1
  rw [sumPaths,← Equiv.sum_comp (Fin.appendEquiv (l+g) m),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have hh : sumPaths l c (fun u => H u (List.ofFn v)) * bare p k c ^ g =
      sumPaths (l+g) c (fun w => H (clip 0 l w) (List.ofFn v)) := by
    rw [← all_paths]
    symm
    refine glue c fun u z hu _ => ?_
    rw [clip_now u z hu,mul_one]
  rw [hh,sumPaths,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [show Fin.appendEquiv (l+g) m (u,v) = Fin.append u v from rfl]
  simp only [List.ofFn_fin_append,clip,List.drop_zero,path,
    List.map_append,List.prod_append,Matrix.smul_mul]
  rw [List.take_append_of_le_length (by simp),
    show (List.ofFn u ++ List.ofFn v).drop (l+g) = List.ofFn v by
      simpa only [List.length_ofFn] using List.drop_left (l₁ := List.ofFn u) (l₂ := List.ofFn v),
    List.take_of_length_le (show (List.ofFn v).length ≤ m by simp)]

theorem frozen (hc : 0 ≤ c) (H : List (Ribbon p k) → List (Ribbon p k) → ℝ)
    (hn : side n = l+g+m+d) :
    total c n p k (fun a => H (clip 0 l (tape a)) (clip (l+g) m (tape a))) =
      ∑ v : Fin m → Ribbon p k,
        (sumPaths l c (fun u => H u (List.ofFn v)) * bare p k c ^ g *
          path c (List.ofFn v) * bare p k c ^ d).trace := by
  rw [← trace_pin hc n (fun w => H (clip 0 l w) (clip (l+g) m w)),hn,freeze,trace_sum]

theorem paths_sum (p k : ℕ) (c : ℝ) (m : ℕ) :
    ∑ v : Fin m → Ribbon p k, path c (List.ofFn v) = bare p k c ^ m := by
  simpa only [sumPaths,one_smul] using all_paths p k c m

end Cut


end Clock
end Half
