module

public import Half.BandFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The exact integer winding forces a correlation with a distant bounded test. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open Cylinder

variable {l s : ℕ} {r R : ℝ}

def sine (w : List (Ribbon p k)) := -Real.sin (turnAngle * sumRod w)

def signal (r : ℝ) := turnAngle / (80 * r^3)

theorem signal_pos (hr : 0 < r) : 0 < signal r := div_pos turn_pos (by positivity)

theorem sine_away (hc : 0 ≤ c) (he : 3*l+s = side n) (p k : ℕ) :
    avg c n p k (fun a => band l l a * sine (clip (3*l) s (reel a))) =
      avg c n p k (fun a => band l l a * Real.sin (turnAngle * band 0 (3*l) a)) := by
  have hh (a : Web n p k) (h : weight c a ≠ 0) :
      sine (clip (3*l) s (reel a)) = Real.sin (turnAngle * band 0 (3*l) a) := by
    have hx := band_add (show 0+(3*l+s) ≤ side n by omega) a
    rw [he,band_all,zero_add] at hx
    obtain ⟨z,hz⟩ := wind_int h
    change -Real.sin (turnAngle * band (3*l) s a) = _
    rw [show turnAngle * band (3*l) s a = -(turnAngle * band 0 (3*l) a) +
        z * (2 * Real.pi) by rw [← hz,hx,turnAngle]; ring,
      Real.sin_add_int_mul_two_pi,Real.sin_neg,neg_neg]
  exact le_antisymm (mono_support hc fun a h => by rw [hh a h])
    (mono_support hc fun a h => by rw [hh a h])

theorem sine_low (hc : 0 ≤ c) (hn : Even (side n)) (hl : Even l)
    (he : 3*l+s = side n) (hr : 0 < r) (hw : r ≤ side n)
    (ht : c * r^2 * (3*l) ≤ side n) (hx : (side n:ℝ) ≤ 4 * r^3 * l)
    (hy : 15360 * turnAngle^2 * Real.exp 1 ≤ r) (hu : 1/10 < U 0 n 1 c false) :
    ∀ᶠ k in atTop, signal r ≤ avg c n n k
      (fun a => band l l a * sine (clip (3*l) s (reel a))) := by
  have hj : c * r^2 * l ≤ side n := by
    linarith only [ht,show 0 ≤ c*r^2*l by positivity]
  have hv := scaled_segment hc (show l+l ≤ side n by omega) hr hw hj
  have hz := scaled_segment hc (show 0+3*l ≤ side n by omega) hr hw
    (show c*r^2*((3*l:ℕ):ℝ) ≤ side n by rw [Nat.cast_mul,Nat.cast_ofNat]; exact ht)
  have hd := side_pos n
  have hq := turn_pos
  have hlower : 1/(40*r^3) ≤ ((l:ℝ)/side n) * (1/10) := by
    field_simp
    linarith
  have hupper : turnAngle^3 * (96 * Real.exp 1 / r^4 + 96 * Real.exp 1 / r^4) ≤
      signal r := by
    unfold signal
    field_simp
    linarith only [hy]
  filter_upwards [hv,hz,(wind_limit hc n false).eventually_const_lt hu] with k h₁ h₂ h₃
  have hh := mono hc (n := n) (p := n) (k := k)
    (F := fun a => turnAngle * (band l l a * band 0 (3*l) a) -
      turnAngle^3 * (band l l a ^ 4 + band 0 (3*l) a ^ 4))
    (G := fun a => band l l a * Real.sin (turnAngle * band 0 (3*l) a))
    (fun _ => sine_linear _ _)
  rw [avg_sub,avg_mul,avg_mul,avg_add] at hh
  rw [sine_away hc he]
  apply le_trans _ hh
  have hf := (mul_le_mul_of_nonneg_left h₃.le (show 0 ≤ (l:ℝ) / side n by positivity)).trans
    (core hc hn hl (by omega) _ _)
  have hc₁ := mul_le_mul_of_nonneg_left (hlower.trans hf) hq.le
  have hc₂ := (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (pow_pos hq 3).le).trans hupper
  rw [show turnAngle * (1/(40*r^3)) = 2*signal r by unfold signal; ring] at hc₁
  linarith only [hc₁,hc₂]

theorem sine_control (hc : 0 ≤ c) (he : 3*l+s = side n) (k : ℕ) :
    (total c n n k (fun a => band l l a * sine (clip (3*l) s (reel a))))^2 ≤
      H n k c l l l * (bare n k c ^ (2*s)).trace := by
  have h := joint (b := l) (l := l) (g := l) (s := s) (d := 0)
    (n := n) (p := n) (k := k) hc sumRod sine (by omega)
  rw [show l+(l+l) = 3*l by omega,zero_add] at h
  have hz := cs' (window (bare n k c) (front n k c l) l l) (block s c sine)
  unfold band
  rw [h,trace_mul_comm _ (bare n k c ^ l)]
  refine le_trans (le_of_eq ?_) (hz.trans (mul_le_mul_of_nonneg_left
    (size_block hc (fun _ => by rw [sine,abs_neg]; exact Real.abs_sin_le_one _) s) (size_nn _)))
  simp only [window,front,Matrix.mul_assoc]

end Clock
end Half
