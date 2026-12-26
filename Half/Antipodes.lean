module

public import Half.PairedMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Direct control of the opposite-strip norm by the lowest mode, with no Fourier tail assumption. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {j l g d m : ℕ}

theorem duo_band (a : Web n p k) (h : 2*j+2*l ≤ side n) :
    band (2*j) (2*l) a = ∑ i ∈ Ico j (j+l), duo i a := by
  rw [paired_sum a _ _ h,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rfl

theorem pair_clip (hc : 0 ≤ c) (hm : side n = 2*m) (hl : Even l)
    (he : side n = 2*l + 2*g + 2*d) (hg : side n ≤ 8*g) (hd : 8*(l+g) ≤ 3*side n)
    (p k : ℕ) :
    H p k c l g d / freeZ 0 c n p ≤
      avg c n p k (fun a => amp (stair (first n)) a) - avg c n p k (fun a => winding a ^ 2) := by
  rw [H_eq hc he,neg_div,← avg_def,pair_expand hm]
  obtain ⟨h,hh⟩ := hl
  let J := Ico (h+g) (h+g+h)
  have hj : J ⊆ range m := by
    intro j hj
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (by omega))
  have hx (a : Web n p k) : band 0 l a = ∑ i ∈ range h, duo i a := by
    have h₁ := paired_sum a 0 h (by omega)
    rw [show 2*h = l by omega] at h₁
    simpa only [duo,mul_zero,zero_add] using h₁
  have hy (a : Web n p k) : band (l+2*g) l a = ∑ j ∈ J, duo j a := by
    have h₂ := duo_band a (j := h+g) (l := h) (by omega)
    rw [show 2*(h+g) = l+2*g by omega,show 2*h = l by omega] at h₂
    exact h₂
  simp only [hx,hy,Finset.sum_mul,Finset.mul_sum,avg_sum,← sum_neg_distrib]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := range h)
    (range_mono (show h ≤ m by omega)) (fun i hi _ => sum_nonneg fun j hj =>
      pair_positive hc hm (mem_range.mp hi) (mem_range.mp hj) p k _))
  refine sum_le_sum fun i hi => ?_
  have him : i < m := (mem_range.mp hi).trans_le (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hj fun j hj _ =>
    pair_positive hc hm him (mem_range.mp hj) p k _)
  refine sum_le_sum fun j hu => ?_
  have hjm := mem_range.mp (hj hu)
  rw [mem_range] at hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
  have hcos := far_cos (n := n) (i := i) (j := j) (by omega) (by omega)
  have hs := pair_sign hc hm him hjm (by omega) p k
  unfold pairTerm
  linarith only [mul_nonneg_of_nonpos_of_nonpos hcos hs]

theorem short_upper (hc : 0 ≤ c) (he : side n = 2*l + 2*g + 2*d) (p : ℕ)
    (hb : (l:ℝ) ≤ side p) :
    ∀ᶠ k in atTop, H p k c l g d ≤ (c+1) * freeZ 0 c n p := by
  have hu (b : ℕ) (hl : b+l ≤ side n) :
      ∀ᶠ k in atTop, avg c n p k (fun a => band b l a ^ 2) < c+1 := by
    apply (band_second hc hl p).eventually_lt_const
    exact (width_bound hc hl p).trans_lt ((mul_le_of_le_one_right hc
      ((div_le_one (side_pos p)).mpr hb)).trans_lt (lt_add_one _))
  filter_upwards [hu 0 (by omega),hu (l+2*g) (by omega)] with k h₁ h₂
  have ht : -total c n p k (fun a => band 0 l a * band (l+2*g) l a) / freeZ 0 c n p ≤ c+1 := by
    have hx := nn (k := k) (n := n) (p := p) hc
      (F := fun a => band 0 l a^2 + band (l+2*g) l a^2 +
        2*(band 0 l a * band (l+2*g) l a))
      (fun a => by nlinarith only [sq_nonneg (band 0 l a + band (l+2*g) l a)])
    rw [avg_add,avg_add,avg_mul] at hx
    rw [neg_div,← avg_def]
    linarith only [hx,h₁,h₂]
  rw [H_eq hc he]
  exact (div_le_iff₀ (freeZ_pos ..)).mp ht

end Clock
end Half
