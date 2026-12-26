module

public import Half.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Self-averaging of pair estimates and a comparison on each multiplicative interval. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {k n : ℕ} {d : Lattice} {c : ℝ}

theorem disjoint_probes (hc : 0 ≤ c) (hd : d.1 < k) (hd' : d.2 < k) (hne : d ≠ 0)
    (i j : Fin k) (h : i < j) :
    let n := sampleSide k
    expect c (mat n n (probes d i) * mat n n (probes d j)) ≤
      scalar n c d ^ 2 + 2 * tailBound c k ^ 2 := by
  let n := sampleSide k
  let x := atRect n n (centerAt i)
  let y := atRect n n (shiftAt i d)
  let z := atRect n n (centerAt j)
  let w := atRect n n (shiftAt j d)
  have hk : 0 < k := by omega
  have hxz : k ≤ R (z-x) := distance_gap hk hk hk h 0 0
  have hxw : k ≤ R (w-x) := distance_gap hk hk hd h 0 d.2
  have hyz : k ≤ R (z-y) := distance_gap hk hd hk h d.2 0
  have hyw : k ≤ R (w-y) := distance_gap hk hd hd h d.2 d.2
  have hu := four_upper hc (different hk hyz) (different hk hyw) (distinct_probe j hd hd' hne)
    (small_pair hc hk hxz) (small_pair hc hk hxw) (small_pair hc hk hyz) (small_pair hc hk hyw)
  have he (l : Fin k) : mat n n (probes d l) =
      px (atRect n n (centerAt l)) * px (atRect n n (shiftAt l d)) := by
    simp only [mat,probes,List.map_cons,List.map_nil,xword,mul_one]
  have hi : equalCorr 0 c x y = scalar n c d := by
    rw [← expect_pair]; exact (congrArg (expect c) (he i).symm).trans (probe_value ..)
  have hj : equalCorr 0 c z w = scalar n c d := by
    rw [← expect_pair]; exact (congrArg (expect c) (he j).symm).trans (probe_value ..)
  dsimp only
  rw [he,he,expect,div_le_iff₀ (part_pos ..),sq]
  exact hu.trans_eq (by rw [hi,hj])

def meanError (c : ℝ) (k : ℕ) := (k:ℝ)⁻¹ + 2*tailBound c k ^ 2

theorem sample_compare (hc : 0 ≤ c) (hd : d.1 < k) (hd' : d.2 < k) (hne : d ≠ 0)
    (h₀ : side (sampleSide k) ≤ side n) (hn : side n ≤ 4*side (sampleSide k)) :
    ((scalar n c d - scalar (sampleSide k) c d)^2)^2 ≤
      areaCost c ^ 21 * (4 * meanError c k) := by
  let s := sampleSide k
  let W := probes (k := k) d
  let a := scalar s c d
  have hk : 0 < k := by omega
  have h₁ : 0 ≤ a := equal_nn hc _ _ _
  have h₂ : a ≤ 1 := equal_le_one ..
  have h₃ : side s = 2*(2*k*k) := by unfold s; rw [size_sample hk]; ring
  obtain ⟨h,h'⟩ := probes_fit hd hd' a
  have ht := (sampleMean W a).two_strips hc h₃ h₀ hn h h' (sample_norm W h₁ h₂ hk)
  rw [sample_center W a c (scalar n c d) hk (fun i => probe_value ..)] at ht
  have hp := area_pos c
  refine ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
  refine sample_variance _ hk (fun i => probe_value i d c s)
    (by positivity : 0 ≤ 2 * tailBound c k ^ 2) ?_
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact disjoint_probes hc hd hd' hne i j hlt
  rw [mat,mat,xword_comm]
  exact disjoint_probes hc hd hd' hne j i hlt

end Half
