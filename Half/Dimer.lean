module

public import QXY.Tick
public import QXY.Rectangle
public import QXY.Mirror
public import QXY.EdgePos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square-symmetric matching approximation with independent directed bond fugacities. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {n p k : ℕ}

abbrev Mark := Option Bool
abbrev Ink (k : ℕ) := Fin k → Mark
abbrev Local := Mat (Digit 0) ℂ

def ladder (b : Bool) := spinOp 0 (branch b)

def gate : Mark → Mark → Mark → Mark → Local
  | none, none, none, none => 1
  | some b, none, none, none => ladder b
  | none, some b, none, none => ladder (!b)
  | none, none, some b, none => ladder b
  | none, none, none, some b => ladder (!b)
  | _, _, _, _ => 0

def gates (a : Edge n p → Mark) (x : Rect n p) :=
  gate (a ((x.1-1,x.2),false)) (a (x,false))
    (a ((x.1,x.2-1),true)) (a (x,true))

def matching (a : Edge n p → Mark) := tensor (gates a)

theorem single (e : Edge n p) (b : Bool) :
    matching (picked e b) = edgeOp 0 (gridNet n p) (e,b) := by
  change tensor _ = tensor (here (rectTip e) (ladder b)) *
    tensor (here e.1 (ladder (!b)))
  rw [tensor_mul]
  congr 1
  funext x
  have hn : rectTip e ≠ e.1 := grid_noloop n p e
  by_cases h : x = rectTip e
  · subst x
    rw [here,ite_eq_left rfl,here,ite_eq_right hn,mul_one]
    rcases e with ⟨⟨i,j⟩,d⟩
    cases d <;> simp [gates,rectTip,picked,one_ne_zero_coord,gate]
  rw [here,ite_eq_right h,one_mul]
  rcases e with ⟨⟨i,j⟩,d⟩
  rcases x with ⟨u,v⟩
  cases d <;> simp [gates,picked,rectTip,sub_eq_iff_eq_add,here] at h ⊢ <;>
    split_ifs <;> first | rfl | exact (h (by tauto) (by tauto)).elim

def rate (c : ℝ) (u : Tags (Edge n p)) (e : Edge n p) (b : Bool) := (c:ℂ) * u (e,b)

theorem evolve (c : ℝ) (u : Tags (Edge n p)) :
    Tendsto (fun k => gas (rate c u) matching (dt k) ^ k) atTop
      (𝓝 (exp (network 0 c (gridNet n p) u))) := by
  apply product_limit
  · have hd := deriv_gas (rate c u) matching
    simp only [single,rate,mul_smul,← Finset.smul_sum] at hd
    rw [network,install,Fintype.sum_prod_type]
    exact hd
  rw [gas_zero]
  exact tensor_one

theorem gate_nn (a b c d : Mark) (i j : Digit 0) : RealNN (gate a b c d i j) := by
  have hl (e : Bool) : RealNN (ladder e i j) := by
    cases e
    · exact ⟨_,plus_nn 0 i j,rfl⟩
    exact ⟨_,plus_nn 0 j i,rfl⟩
  unfold gate
  split
  · rw [Matrix.one_apply]
    split
    · exact ⟨1,zero_le_one,Complex.ofReal_one.symm⟩
    exact ⟨0,le_rfl,Complex.ofReal_zero.symm⟩
  all_goals first | exact hl _ | exact ⟨0,le_rfl,Complex.ofReal_zero.symm⟩

def turn (a : Mark) : Mark := a.map Bool.not

theorem gate_swap (a b c d : Mark) : gate a b c d = gate c d a b := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem gate_mirror (a b c d : Mark) :
    Mirror Fin.revPerm (gate a b c d) (gate b a (turn c) (turn d)) := by
  have hl (e : Bool) : Mirror Fin.revPerm (ladder e) (ladder (!e)) := by
    intro i j
    change ladder e i.rev j.rev = _
    cases e <;> simp [ladder,spinOp,branch,ladderC,plus_rev]
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [gate,turn,Option.map,
    Bool.not_not] <;> first | exact Mirror.one _ | exact Mirror.zero _ | exact hl _ |
    simpa only [Bool.not_not] using hl (! _)

end Clock
end Half
