module

public import Half.Alarm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Localisation at the prescribed face in each strip, both on the first copy and on the reflected copy. -/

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


open Scene (reach)
variable {p : ℕ} [NeZero j] {y₀ : ZMod l}


def siren (ρ : ℝ) (n : ℕ) (y : ZMod l) (z : Photo a K (widthAt n) l) :=
  rate ρ n / 2 * Mass.bit (alarm n y z)

theorem alarm_part (h : m = widthAt n*(2*j)) (z : Photo a K m l) (i : ZMod (2*j)) (y : ZMod l) :
    alarm n y (part h (left K) i z) ↔ active n (hub h i y) z := by
  have he : (frame (readSegments _ h z i) (centerAt (widthAt n) y)).residue n 0 =
      survivor n z (hub h i y) := by
    rw [(segment_frame z h i y (width_reach n)).residue_eq,frame_residue,projected]
  have hh (s : Photo a K (widthAt n) l) :
      alarm n y ((mirror (left K)).symm s) ↔ alarm n y s := by
    have ht := alarm_flip (n:=n) rfl ((mirror (left K)).symm s) y
    rw [Equiv.apply_symm_apply] at ht
    exact ht.symm
  unfold part
  split
  · rw [alarm,he]; exact Iff.rfl
  rw [hh,alarm,he]; exact Iff.rfl

abbrev upperRow (y : ZMod l) := Modes.digits (show l*2 = l*2 from rfl) (1, rev y-1)
abbrev lowerRow (y : ZMod l) := Modes.digits (show l*2 = l*2 from rfl) (0,y)

omit [NeZero w] in
theorem alarm_rows (z : Photo a K w (l*2)) (i : ZMod 2) (hy : Inside (reach n) l y₀) :
    alarm n y₀ (rowsAt (q:=l) rfl i z) ↔
      alarm n (Modes.digits (show l*2 = l*2 from rfl) (i,y₀)) z := by
  rw [alarm,alarm,(rows_frame z rfl i y₀ hy).residue_eq]

theorem alarm_twin (h : m = widthAt n*(2*j)) (z : Photo a K m (l*2)) (i : ZMod (2*j))
    (hy : Inside (reach n+1) l y₀) :
    twin (top K) (siren ρ n y₀) (part h (left K) i z) =
    rate ρ n / 2 * Mass.bit (active n (hub h i (lowerRow y₀)) z) +
    rate ρ n / 2 * Mass.bit (active n (hub h i (upperRow y₀)) z) := by
  have ht : Inside (reach n) l y₀ := by unfold Inside at *; omega
  unfold twin siren
  simp only [alarm_up,alarm_rows _ _ ht,alarm_rows _ _ (mirror_row hy),
    alarm_part,lowerRow,upperRow]

omit [NeZero l] in
theorem hub_spread (h : m = widthAt n*v) (y : ZMod l) :
    Spread (gapSize n) (fun i => hub h i y) := by
  intro x u hu
  obtain ⟨z,hz,hh⟩ := hu
  simp only [Near,Prod.fst_zero,sub_zero] at hz
  exact read_within h (by unfold widthAt; have := NeZero.pos (gapSize n); omega) _
    hz.1 (congrArg Prod.fst hh)


end Vortex

end Sheet
end Half
