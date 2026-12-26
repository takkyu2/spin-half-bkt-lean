module

public import Half.BandFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pin all outgoing horizontal cuts of a finite sequence. No positivity of eigenvalues is required. -/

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


def pin (c : ℝ) (v : Ribbon p k) : TM p k :=
  Matrix.of fun x y => if y = v then bare p k c x y else 0

def path (c : ℝ) (w : List (Ribbon p k)) := (w.map (pin c)).prod

def sumPaths (l : ℕ) (c : ℝ) (F : List (Ribbon p k) → ℝ) : TM p k :=
  ∑ v : Fin l → Ribbon p k, F (List.ofFn v) • path c (List.ofFn v)

theorem path_nn (hc : 0 ≤ c) (w : List (Ribbon p k)) : PositiveEntries (path c w) := by
  induction w with
  | nil => exact positive_one
  | cons v w ih =>
    refine PositiveEntries.mul (fun x y => ?_) ih
    simp only [pin,Matrix.of_apply]
    split
    · exact bare_nn hc _ _ _ _
    exact le_rfl

theorem all_paths (p k : ℕ) (c : ℝ) (l : ℕ) :
    sumPaths l c (fun _ => 1) = bare p k c ^ l := by
  simp only [sumPaths,one_smul,path]
  have he : bare p k c = ∑ v : Ribbon p k, pin c v := by
    ext x y
    simp [pin,Matrix.sum_apply]
  rw [he,ordered_pow]

theorem glue (c : ℝ) {F G H : List (Ribbon p k) → ℝ}
    (he : ∀ u v, u.length = l → v.length = m → H (u++v) = F u * G v) :
    sumPaths (l+m) c H = sumPaths l c F * sumPaths m c G := by
  rw [sumPaths,sumPaths,sumPaths,← Equiv.sum_comp (Fin.appendEquiv l m),Fintype.sum_prod_type,
    Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change H (List.ofFn (Fin.append u v)) • path c (List.ofFn (Fin.append u v)) = _
  rw [List.ofFn_fin_append,he _ _ (List.length_ofFn ..) (List.length_ofFn ..),
    path,path,path,List.map_append,List.prod_append,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

def tape (a : Web n p k) := List.ofFn (hRoll a ∘ zIndex n)

theorem trace_pin (hc : 0 ≤ c) (n : ℕ) (F : List (Ribbon p k) → ℝ) :
    (sumPaths (side n) c F).trace = total c n p k (fun a => F (tape a)) := by
  let e : Rolls n p k ≃ (Fin (side n) → Ribbon p k) :=
    (zIndex n).symm.arrowCongr (Equiv.refl _)
  rw [sumPaths,trace_sum,← Equiv.sum_comp e,total,← Equiv.sum_comp (rollEquiv n p k).symm,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [trace_smul,smul_eq_mul]
  have he : path c (List.ofFn (e s)) = cycleProd (fun x => pin c (s x)) := by
    rw [path,List.map_ofFn]; rfl
  rw [he,cycle_trace,sum_eq_single_of_mem s (mem_univ _)]
  · simp only [pin,Matrix.of_apply,ite_true,bare,transfer,mul_one]
    rw [Fintype.prod_sum,Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [weight_eq hc,mul_comm]
    rfl
  intro t _ hts
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hts
  exact prod_eq_zero (mem_univ x) (by simp [pin,hx])

end Cut


end Clock
end Half
