module

public import Half.Late
public import Half.TargetWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! If no prescribed word is missing, a surviving centre has no opposite residual in its inner ball. -/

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


def blocked (n : ℕ) (i : Sites m l) (z : Photo a K m l) :=
  ∃ x ∈ disc (2^n), ∀ t : Fin K, t.val < 2^(n/2) →
    Dark (keys m l (lift i) x t) (target (lift i) x) z

theorem unblocked (z : Photo a K m l) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l)
    (hb : ¬ blocked n i z) (hj : 0 < j) (he : n/2 ≤ j) (hj' : j ≤ n)
    (hu : Within (2^j) u i) :
    Alike (survivor j z i) (survivor j z u) := by
  obtain ⟨x,hx,hu⟩ := hu
  have hn : 2^j ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hj'
  have hv : x ∈ disc (2^n) := in_disc.mpr (hx.upper hn)
  have h₁ := gap_room n
  have hp : 0 < (2:ℕ)^j := by positivity
  unfold blocked at hb
  push Not at hb
  obtain ⟨t,ht,ha⟩ := hb x hv
  rw [survivor_eq z j (lift i+x) (show project m l (lift i+x) = u by rw [map_add,projected,← hu])]
  exact finish_pair z t ha (by omega) (by omega) hx
    (ht.trans_le (Nat.pow_le_pow_right (by decide) he)) hj

theorem survivor_alike (z : Photo a K m l) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l)
    (hb : ¬ blocked n i z) (hj : 0 < j)
    (he : n/2 ≤ j) (hj' : j ≤ n) (hu : Within (2^j) u i) :
    Alike (survivor n z i) (survivor j z u) := by
  have ht := unblocked z hm hl hb hj he hj' hu
  have hs := (photo z).remains hj' (lift i)
  change (0 ≤ survivor n z i ∧ survivor n z i ≤ survivor j z i) ∨
    (survivor j z i ≤ survivor n z i ∧ survivor n z i ≤ 0) at hs
  unfold Alike at *
  omega

omit [NeZero m] [NeZero l] in
theorem key_count (x y : P) (t : Fin K) : (keys m l x y t).card ≤ 8 :=
  card_image_le.trans (neighbours_size ..)

theorem key_disjoint {x y : P} {t v : Fin K} (hx : Near r x 0) (hy : Near r y 0)
    (he : (r+1)+(r+1) ≤ s) (hu : Within s i u → t = v → False) :
    Disjoint (keys m l (lift i) x t) (keys m l (lift u) y v) := by
  rw [disjoint_left]
  intro q ht hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨w,hw,hh⟩ := mem_image.mp hv
  obtain ⟨heq,hvt⟩ := Prod.mk.inj hh
  have h₁ := (neighbours_near hx hz).within (m:=m) (l:=l)
  have h₂ := (neighbours_near hy hw).within (m:=m) (l:=l)
  rw [projected] at h₁ h₂
  rw [heq] at h₂
  exact hu (h₁.symm.join h₂ he) hvt.symm


end Vortex

end Sheet
end Half
