module

public import Half.Batch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact contraction of two disjoint column intervals, with both periodic gaps retained. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {b d l s g j : ℕ}

def clip (b l : ℕ) (w : List (Ribbon p k)) := (w.drop b).take l

def band (b l : ℕ) (a : Web n p k) := sumRod (clip b l (reel a))

theorem clip_jump (u v : List (Ribbon p k)) (hu : u.length = b) (l g : ℕ) :
    clip (b+g) l (u++v) = clip g l v := by
  rw [clip,← List.drop_drop,← hu,List.drop_left]
  rfl

theorem clip_now (u v : List (Ribbon p k)) (hu : u.length = l) :
    clip 0 l (u++v) = u := by rw [clip,List.drop_zero,← hu,List.take_left]

theorem blank (b d : ℕ) (F : List (Ribbon p k) → ℝ) (c : ℝ) :
    block (b+d) c (fun w => F (w.drop b)) = bare p k c ^ b * block d c F := by
  rw [← block_one]
  apply block_concat
  intro u v hu _
  rw [← hu,List.drop_left,one_mul]

theorem tail (l d : ℕ) (F : List (Ribbon p k) → ℝ) (c : ℝ) :
    block (l+d) c (fun w => F (clip 0 l w)) = block l c F * bare p k c ^ d := by
  rw [← block_one]
  apply block_concat
  intro u v hu _
  rw [clip_now u v hu,mul_one]

theorem two_blocks (b l g s d : ℕ) (F G : List (Ribbon p k) → ℝ) (c : ℝ) :
    block (b+(l+(g+(s+d)))) c (fun w => F (clip b l w) * G (clip (b+(l+g)) s w)) =
      bare p k c ^ b * (block l c F * (bare p k c ^ g * (block s c G * bare p k c ^ d))) := by
  rw [← tail,← blank]
  have h : block (l+(g+(s+d))) c (fun w => F (clip 0 l w) * G (clip (l+g) s w)) =
      block l c F * block (g+(s+d)) c (fun w => G (clip 0 s (w.drop g))) := by
    apply block_concat
    intro u v hu _
    rw [clip_now u v hu,clip_jump u v hu]
    simp only [clip,List.drop_zero]
  rw [← h,← blank]
  congr 1
  funext w
  simp only [clip,List.drop_drop,Nat.add_zero]

theorem joint (hc : 0 ≤ c) (F G : List (Ribbon p k) → ℝ)
    (h : side n = b+(l+(g+(s+d)))) :
    total c n p k (fun a => F (clip b l (reel a)) * G (clip (b+(l+g)) s (reel a))) =
      (block l c F * bare p k c ^ g * block s c G * bare p k c ^ (d+b)).trace := by
  rw [← block_trace hc n (fun w => F (clip b l w) * G (clip (b+(l+g)) s w)),h,
    two_blocks,trace_mul_comm,pow_add]
  simp only [Matrix.mul_assoc]

theorem cross_band (hc : 0 ≤ c) (hb : b + l ≤ j) (hj : j+s ≤ side n) :
    total c n p k (fun a => band b l a * band j s a) =
      (front p k c l * bare p k c ^ (j-(b+l)) * front p k c s *
        bare p k c ^ (side n - (j+s) + b)).trace := by
  have h := joint (b := b) (l := l) (g := j-(b+l)) (s := s) (d := side n - (j+s))
    (n := n) (p := p) (k := k) hc sumRod sumRod (by omega)
  rw [show b+(l+(j-(b+l))) = j by omega] at h
  exact h

end Clock
end Half
