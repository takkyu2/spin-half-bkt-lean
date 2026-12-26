module

public import Half.AlarmExpense
public import Half.SingleWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Exponential suppression of a residual vortex at one prescribed interior site of a twisted sample. -/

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


def fault (n : ℕ) (i : Sites m l) (z : Photo a K m l) :=
  (spiral true z).residue n (lift i) ≠ 0

theorem fault_view (hm : widthAt n*2 ≤ m) (i : Sites m l) (z : Photo a K m l) :
    alarm n i.2 (view (widthAt n) true (dial K) i.1 z) ↔
      fault n (cursor m l (widthAt n) i) z := by
  rw [alarm,(view_frame z true hm i (width_reach n)).residue_eq,fault,
    spiral_residue true z n _ (project_origin i),(shifted _ _).residue_eq,zero_add]

theorem fault_bound (hs : Sparse hr K n) (g : a*l ≤ side p)
    (h : 2*(a*l) ≤ side p) (dl : Dyad l) (hh : widthAt n ≤ l)
    (hw : m = widthAt n*2*(2*j)) (i : Sites m l) (hy : Inside (reach n+1) l i.2) :
    (law hr g m true (Label K)).chance (fault n i) ≤
      Real.exp (2000*ρ+1+leak ρ p a m - rate ρ n/2) := by
  have hm : widthAt n*2 ≤ m := by
    exact (Nat.le_mul_of_pos_right _ (NeZero.pos _)).trans_eq hw.symm
  obtain ⟨u,rfl⟩ := (cursor m l (widthAt n)).surjective i
  rw [cursor_at] at hy
  have he := single_window hr g (q:=gapSize n) rfl rfl hw true (dial K) u.1 _
    (alarm_expense hs g h dl hh (show Inside _ l u.2 from hy))
  apply he.markov
  intro z hz
  rw [siren,Mass.bit_yes ((fault_view hm u z).mpr hz),mul_one]

def broken (n : ℕ) (z : Photo a K m l) :=
  ∃ i : Sites m l, Inside (reach n+1) l i.2 ∧ fault n i z

theorem broken_bound (hs : Sparse hr K n) (g : a*l ≤ side p)
    (h : 2*(a*l) ≤ side p) (dl : Dyad l) (hh : widthAt n ≤ l)
    (hw : m = widthAt n*2*(2*j)) (he : (m:ℝ)*l ≤ Real.exp C) :
    (law hr g m true (Label K)).chance (broken n) ≤
      Real.exp (C+(2000*ρ+1+leak ρ p a m - rate ρ n/2)) := by
  let P := law hr g m true (Label K)
  refine P.union_bound _ (fun i z => Inside (reach n+1) l i.2 ∧ fault n i z)
    (fun _ hz => hz) ?_ (by simpa [Sites,Modes.R,ZMod.card] using he)
  intro i
  by_cases hi : Inside (reach n+1) l i.2
  · exact (P.chance_le (fun _ hz => hz.2)).trans (fault_bound hs g h dl hh hw i hi)
  simp [Mass.chance,Mass.avg,Mass.bit,hi,(Real.exp_pos _).le]


end Vortex

end Sheet
end Half
