module

public import Half.Annuli
public import Half.Stokes
public import Half.Obstructed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! On a clean band the earlier and later corrected fields have equal circulation. The signed charge is at least one. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


variable {d : Band n} (z : Photo a K m l)

theorem empty_band (hd : ¬dirty d i z)
    (hu : size d < rad u i) (he : rad u i ≤ 8*size d) :
    survivor (lag n) z u = 0 := by
  by_contra hh
  exact hd ⟨u,hu,he,hh⟩

theorem lag_rank (d : Band n) : lag n ≤ rank d := by unfold lag rank; omega

theorem on_band (hd : ¬dirty d i z) (b : Bool) :
    ∑ u, slope b (taper (size d) i) u * tally (lag n) b z u =
    ∑ u, slope b (taper (size d) i) u * tally (rank d) b z u := by
  refine sum_congr rfl fun u _ => ?_
  by_cases he : slope b (taper (size d) i) u = 0
  · rw [he,zero_mul,zero_mul]
  rw [tally_agree z u (lag_rank d) b]
  intro v hv
  have hh := taper_support (size_pos d) he
  have hp := size_pos d
  have hz := near_bound (v':=i) _ _ hv
  have hh' := near_bound (v':=i) _ _ hv.symm
  apply empty_band z hd <;> unfold size at * <;> omega

def polarity (n : ℕ) (i : Sites m l) (z : Photo a K m l) : Bool := decide (survivor n z i < 0)

theorem band_circulation (h : Big n) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l)
    (hd : ¬dirty d i z) (ha : active n i z) (hb : ¬blocked n i z) :
    4 ≤ spinSign (polarity n i z) *
      ((∑ u, slope false (taper (size d) i) u * tally (lag n) false z u) +
       (∑ u, slope true (taper (size d) i) u * tally (lag n) true z u)) := by
  rw [on_band z hd,on_band z hd,integrate_curl,mul_sum]
  obtain ⟨hj,hlow,hu⟩ := rank_range h d
  have he {u} := survivor_alike (u:=u) z hm hl hb hj hlow hu
  have ht (u) : 0 ≤ spinSign (polarity n i z) *
      (taper (size d) i u * (4*(survivor (rank d) z u:ℝ))) := by
    by_cases hn : rad u i ≤ size d
    · rw [plateau (size_pos d) (rad_le.mp (by omega)),one_mul,mul_left_comm]
      exact mul_nonneg (by norm_num) (aligned ha (he (rad_le.mp hn)))
    by_cases hw : rad u i ≤ 8*size d
    · have hs : survivor (rank d) z u = 0 := by
        by_contra hw'
        exact residue_support z u (lag_rank d) hw' (empty_band z hd (by omega) hw)
      simp [hs]
    simp [far_zero (i:=i) (u:=u) (size_pos d) (by omega)]
  refine le_trans ?_ (single_le_sum (fun u _ => ht u) (mem_univ i))
  rw [plateau (size_pos d) (.self ..),one_mul,mul_left_comm]
  have hs := aligned_self ha (he (u:=i) (.self ..)) (residue_support z i hu ha)
  unfold polarity
  linarith


end Vortex

end Sheet
end Half
