module

public import Half.SpinSeam
public import Half.RealTick
public import Half.Web
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A spatially symmetric auxiliary clock in the real frame, with optional seam. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}


abbrev Color := Option Bool
abbrev Cable (k : ℕ) := Fin k → Color

def change (d : Bool) (a : Color) := a.map (axis d)

def gate : Color → Color → Color → Color → Q
  | none, none, none, none => 1
  | some b, none, none, none => pauli b
  | none, some b, none, none => pauli b
  | none, none, some b, none => pauli b
  | none, none, none, some b => pauli b
  | _, _, _, _ => 0

def gates (d : Bool) (a : Edge n p → Color) (x : Rect n p) :=
  gate (a ((x.1-1,x.2),false)) (change (d && lastCoord x.1) (a (x,false)))
    (a ((x.1,x.2-1),true)) (a (x,true))

def matching (d : Bool) (a : Edge n p → Color) := tensor (gates d a)

theorem single (d : Bool) (e : Edge n p) (b : Bool) :
    matching d (picked e b) = s (rectTip e) b * s e.1 (axis (d && seamX e) b) := by
  change tensor _ = tensor (here (rectTip e) (pauli b)) *
    tensor (here e.1 (pauli _))
  rw [tensor_mul]
  congr 1
  funext x
  have hn : rectTip e ≠ e.1 := grid_noloop n p e
  by_cases h : x = rectTip e
  · subst x
    rw [here,ite_eq_left rfl,here,ite_eq_right hn,mul_one]
    rcases e with ⟨⟨i,j⟩,u⟩
    cases u <;> simp [gates,rectTip,picked,one_ne_zero_coord,gate,change]
  rw [here,ite_eq_right h,one_mul]
  rcases e with ⟨⟨i,j⟩,u⟩
  rcases x with ⟨z,v⟩
  cases u <;> simp [gates,picked,rectTip,sub_eq_iff_eq_add,here,seamX] at h ⊢ <;>
    split_ifs <;> first | rfl | (rename_i he; rcases he with ⟨rfl,rfl⟩; rfl) | exact (h (by tauto) (by tauto)).elim

def rate (r : ℝ) (d : Bool) (e : Edge n p) (b : Bool) := r * phase (d && seamX e) b

open scoped Matrix.Norms.Operator in
theorem evolve (r : ℝ) (n p : ℕ) (d : Bool) :
    Tendsto (fun k => gas (rate r d) (matching (n := n) (p := p) d) (dt k) ^ k) atTop
      (𝓝 (exp (r • seamGen n p d))) := by
  apply product_limit
  · have hd := deriv_gas (rate (n := n) (p := p) r d) (matching d)
    simp only [single,rate,mul_smul] at hd
    simp only [seamGen,twistedBond,Matrix.mul_smul,Finset.smul_sum]
    exact hd
  rw [gas_zero]
  exact tensor_one

theorem gate_swap (w e u v : Color) : gate w e u v = gate u v w e := by
  cases w <;> cases e <;> cases u <;> cases v <;> rfl

theorem gate_flip (w e u v : Color) : gate w e u v = gate e w u v := by
  cases w <;> cases e <;> cases u <;> cases v <;> rfl

end Sheet
end Half
