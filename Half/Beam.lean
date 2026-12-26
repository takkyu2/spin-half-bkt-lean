module

public import Half.Spot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contraction to the quantum trace for direct, reflected and joint phases. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


open scoped Matrix
open Mix

variable {l m : ℕ}

theorem score_add (U V : ℕ → Tile p k) (a : Web n p k) :
    score (U+V) a = score U a + score V a := by simp [score,sum_add_distrib]

theorem trace_limit (hc : 0 ≤ c) {φ : Edge n p → ℝ} {W : (k : ℕ) → ℕ → Tile p k}
    (h : ∀ k (a : Web n p k), score (W k) a = linear φ a) :
    Tendsto (fun k => (line c (side n) (W k)).trace.re) atTop
      (𝓝 (ch c (gridNet n p) φ * freeZ 0 c n p)) := by
  rw [ch,← freeZ_eq,div_mul_cancel₀ _ (freeZ_pos ..).ne']
  simp_rw [tile_trace hc,h]
  exact cosine ..

theorem clear_limit (hc : 0 ≤ c) (n p : ℕ) :
    Tendsto (fun k => (white p k c ^ side n).trace.re) atTop (𝓝 (freeZ 0 c n p)) := by
  simp_rw [← line_blank,tile_trace hc]
  simpa [total,score] using! empty c n p

theorem clear_hs (hc : 0 ≤ c) (hn : side n = 2*l) (p : ℕ) :
    Tendsto (fun k => hs (white p k c ^ l)) atTop (𝓝 (freeZ 0 c n p)) := by
  have h := clear_limit hc n p
  rw [hn,two_mul] at h
  simpa only [hs_trace,conjTranspose_pow,blank_star,pow_add] using h

namespace Spot

variable {q r : Spot}

def lights (q r : Spot) (p k : ℕ) := q.beam p k + r.beam p k
def lit (q r : Spot) (p k : ℕ) (c : ℝ) (l : ℕ) := line c l (lights q r p k)
def sense (q r : Spot) (n p : ℕ) (c : ℝ) :=
  ch c (gridNet n p) (q.test n p + r.test n p)

theorem steady (hc : 0 ≤ c) (hn : side n = l+m) (hq : q.x < l) (hr : r.x < l) (p : ℕ) :
    Tendsto (fun k => (lit q r p k c l * white p k c ^ m).trace.re) atTop
      (𝓝 (sense q r n p c * freeZ 0 c n p)) := by
  have he (k) : lit q r p k c l * white p k c ^ m = line c (side n) (lights q r p k) := by
    rw [lit,← line_blank,hn]
    symm
    apply line_split c (fun _ _ => rfl)
    intro i hi
    simp only [lights,Pi.add_apply,Pi.zero_apply,below q hq (show l ≤ l+i by omega),
      below r hr (show l ≤ l+i by omega),add_zero]
  simp_rw [he]
  unfold sense
  refine trace_limit hc fun k a => ?_
  rw [lights,score_add,beam_score q (by omega),beam_score r (by omega),linear_add]

theorem shine (hc : 0 ≤ c) (hn : side n = 2*l) (hq : q.x + 1 < l) (hr : r.x + 1 < l) (p : ℕ) :
    Tendsto (fun k => hs (lit q r p k c l)) atTop
      (𝓝 (ch c (gridNet n p) (q.test n p + r.test n p +
        ((q.mir l).test n p + (r.mir l).test n p)) * freeZ 0 c n p)) := by
  let W (k : ℕ) := lights q r p k + (mirror l (q.beam p k) + mirror l (r.beam p k))
  have he (k) : lit q r p k c l * (lit q r p k c l)ᴴ = line c (side n) (W k) := by
    rw [lit,line_back,hn,two_mul]
    symm
    apply line_split
    · intro i hi
      simp [W,mirror,hi]
    intro i hi
    simp only [W,Pi.add_apply,lights,below q (show q.x < l by omega) (show l ≤ l+i by omega),
      below r (show r.x < l by omega) (show l ≤ l+i by omega),zero_add,mirror,
      show ¬l+i < l by omega,ite_false,show 2*l-1-(l+i)=l-1-i by omega]
    funext s t v
    simp [back,add_comm]
  simp_rw [hs_trace,he]
  refine trace_limit hc fun k a => ?_
  simp only [W,lights,score_add,linear_add,beam_score q (by omega : q.x < side n),
    beam_score r (by omega : r.x < side n),mirror_score q hn hq,mirror_score r hn hr]

end Spot


end Clock
end Half
