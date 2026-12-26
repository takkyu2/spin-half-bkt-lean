module

public import Half.SignCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Add one switchable parallel bond at each defect. Two relative phase fields use the same positive cone. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


abbrev Pair (E : Type) := E × Bool
abbrev Lift (E : Type) := (E × Bool) × Bool

def twice (g : Net E X) : Net (Pair E) X := fun a => g a.1
def flip (E : Type) (a : Pair E) := a.2
def tower (g : Net E X) := cover (twice g) (flip E)
def active (d : E → Bool) (a : Pair E) : ℝ := if a.2 then if d a.1 then 1 else 0 else 1
def mark (s : E → Bool) (a : Pair E) : ℂ := reflectSign (s a.1) a.2

def coupled (g : Net E X) (d : E → Bool) (p : BlockIndex (Pair E)) :=
  (active d p.1.1 : ℂ) • sheetBlock 0 (twice g) (flip E) p

def hops (g : Net E X) (d : E → Bool) (p : Lift E × Bool) :=
  (active d p.1.1 : ℂ) • edgeOp 0 (tower g) p

omit [Fintype E] in
theorem active_nn (d : E → Bool) (a : Pair E) : RealNN (active d a) := by
  refine ⟨active d a,?_,rfl⟩
  unfold active; split_ifs <;> norm_num

omit [Fintype E] in
theorem coupled_good (g : Net E X) (d : E → Bool) : TraceGood (coupled g d) :=
  good_generated (block_good 0 (twice g) (flip E))
    fun _ => Generated.smul (active_nn _ _) (Generated.letter _)

omit [Fintype E] in
theorem hops_good (g : Net E X) (d : E → Bool) : TraceGood (hops g d) :=
  good_generated (edge_good 0 (tower g))
    fun _ => Generated.smul (active_nn _ _) (Generated.letter _)

theorem switch_cost (g : Net E X) (d : E → Bool) (w : Pair E → ℂ) :
    realZ c (coupled g d) (fun p => w p.1.1) =
    realZ c (hops g d) (fun p => w p.1.1 * oppTags (flip E) p) := by
  let v : Tags (Lift E) := fun p => w p.1.1 * oppTags (flip E) p * active d p.1.1
  have he : realZ c (hops g d) (fun p => w p.1.1 * oppTags (flip E) p) =
      netZ 0 c (tower g) v := by simp only [netZ,realZ,hops,v,install,smul_smul]
  rw [he,tower,cover_trace,realZ]
  congr 3
  simp only [install,twoSheet,Fintype.sum_prod_type,coupled,v]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  have h := congrArg ((w (e,j)) • (active d (e,j) : ℂ) • ·)
    (mode_switch j b (copySpin 0 (g e true) b) (copySpin 0 (g e false) (!b)))
  simp only [copy_mode,Finset.smul_sum,smul_smul] at h
  simp only [sheetBlock,flip,twice,oppTags,crossedTerm,smul_smul,copySpin] at *
  simpa only [mul_assoc,mul_comm (active d (e,j) : ℂ)] using h

def freq (s : E → Bool) (p : Lift E × Bool) : ℤ :=
  if s p.1.1.1 && p.1.1.2 then signStep p.1.2 * signStep p.2 else 0

omit [Fintype E] in
theorem freq_mark (s : E → Bool) (p : Lift E × Bool) :
    parity (freq s) p = mark s p.1.1 := by
  rcases p with ⟨⟨⟨e,i⟩,j⟩,b⟩
  cases i <;> cases j <;> cases b <;> cases h : s e <;>
    norm_num [parity,freq,mark,reflectSign,signStep,h]

theorem peel (hc : 0 ≤ c) (g : Net E X) (d s : E → Bool) :
    realZ c (coupled g d) (fun _ => 1) - realZ c (coupled g d) (fun p => mark s p.1.1) ≤
    realZ c (hops g d) (fun _ => 1) - realZ c (hops g d) (parity (freq s)) := by
  rw [switch_cost (c := c) g d (fun _ => 1),switch_cost (c := c) g d (mark s)]
  simp only [one_mul,← freq_mark]
  refine (le_abs_self _).trans (signed hc (hops_good g d) ?_ ?_)
  · rintro ⟨⟨⟨e,i⟩,j⟩,b⟩
    cases i <;> cases j <;> cases b <;> simp [oppTags,flip,opposite,chirality]
  intro p
  unfold parity
  split <;> simp


end Mix
end Half
