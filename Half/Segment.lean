module

public import Half.Sandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interval probes, including arbitrary starting columns, before taking any thermodynamic limit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {b l j : ℕ}

def row (a : Web n p k) (i : ℕ) := rod (vRoll a (i : Coord n))

def segment (b l : ℕ) (x : Coord n) : ℝ := if x.val ∈ Ico b (b+l) then 1 else 0

theorem coord_sum (f : Coord n → ℝ) :
    ∑ x, f x = ∑ i ∈ range (side n), f i := by
  rw [← Equiv.sum_comp (zIndex n) f,← Fin.sum_univ_eq_sum_range (fun i => f i)]
  rfl

theorem band_range (hl : b+l ≤ side n) (a : Web n p k) :
    band b l a = ∑ i ∈ range l, row a (b+i) := by
  have he : clip b l (reel a) = List.ofFn fun i : Fin l => vRoll a ((b+i.val : ℕ) : Coord n) := by
    unfold clip reel
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,List.length_ofFn]; omega
    intro i hi hj
    rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
    rfl
  rw [band,he,sumRod,List.map_ofFn,List.sum_ofFn,← Fin.sum_univ_eq_sum_range]
  rfl

theorem band_add (h : b+(l+j) ≤ side n) (a : Web n p k) :
    band b (l+j) a = band b l a + band (b+l) j a := by
  rw [band_range h,band_range (by omega : b+l ≤ side n),
    band_range (by omega : b+l+j ≤ side n),sum_range_add]
  simp only [Nat.add_assoc]

theorem band_all (a : Web n p k) : band 0 (side n) a = winding a := by
  rw [winding,coord_sum,band_range (by omega)]
  simp [row]

theorem segment_sum (hl : b+l ≤ side n) (f : Coord n → ℝ) :
    ∑ x, segment b l x * f x = ∑ i ∈ range l, f ((b+i : ℕ) : Coord n) := by
  rw [coord_sum]
  have he : (range (side n)).filter (fun i : ℕ => (i:Coord n).val ∈ Ico b (b+l)) =
      Ico b (b+l) := by
    ext i
    rw [mem_filter,mem_range]
    refine ⟨fun h => by simpa only [ZMod.val_natCast_of_lt h.1] using h.2,fun h => ?_⟩
    have hlt := (mem_Ico.mp h).2.trans_le hl
    exact ⟨hlt,by rwa [ZMod.val_natCast_of_lt hlt]⟩
  simp only [segment,ite_mul,one_mul,zero_mul,← sum_filter,he,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]

theorem segment_run (hl : b+l ≤ side n) (a : Web n p k) :
    run (segment b l) a = band b l a := by rw [run,segment_sum hl,band_range hl]; rfl

theorem segment_sq (hl : b+l ≤ side n) :
    ∑ x : Coord n, segment b l x ^ 2 = (l:ℝ) := by
  have h := segment_sum hl (fun _ => 1)
  simp only [mul_one,sum_const,card_range,nsmul_eq_mul] at h
  rw [← h]
  exact sum_congr rfl fun x _ => by unfold segment; split <;> norm_num

def widthVar (c : ℝ) (n p b l : ℕ) := response c (field p (segment b l (n := n)))

theorem band_second (hc : 0 ≤ c) (hl : b+l ≤ side n) (p : ℕ) :
    Tendsto (fun k => avg c n p k fun a => band b l a ^ 2) atTop (𝓝 (widthVar c n p b l)) := by
  simpa only [widthVar,segment_run hl] using run_second hc (segment b l (n := n)) p

theorem width_bound (hc : 0 ≤ c) (hl : b+l ≤ side n) (p : ℕ) :
    widthVar c n p b l ≤ c * (l / (side p:ℝ)) := by
  simpa only [widthVar,segment_sq hl] using run_bound hc (segment b l (n := n)) p

theorem avg_sum {I : Type} (s : Finset I) (f : I → Web n p k → ℝ) :
    avg c n p k (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg c n p k (f i) := by
  simp only [avg_def,total,← Finset.sum_div,Finset.mul_sum]
  rw [sum_comm]

end Clock
end Half
