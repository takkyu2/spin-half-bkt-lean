module

public import Half.FoldTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero-field finite graphs and unoriented graph isomorphisms with a two-point insertion. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace

variable {X Y E F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype F] {g : Net E X} {h : Net F Y}

def energy (c : ℝ) (g : Net E X) := network 0 c g (neutral E)
def totalZ (c : ℝ) (g : Net E X) := netZ 0 c g (neutral E)
def numerator (c : ℝ) (g : Net E X) (x y : X) :=
  (exp (energy c g) * bond x y).trace.re

def Match (e : X ≃ Y) (g : Net E X) (h : Net F Y) : Prop :=
  ∃ u : E ≃ F, ∀ a,
    (e (g a true) = h (u a) true ∧ e (g a false) = h (u a) false) ∨
    (e (g a true) = h (u a) false ∧ e (g a false) = h (u a) true)

theorem energy_eq (c : ℝ) (g : Net E X) :
    energy c g = (c:ℂ) • ∑ a, bond (g a true) (g a false) := by
  simp only [energy,network,install,Fintype.sum_prod_type,Fintype.sum_bool,neutral,
    one_smul,edgeOp,Bool.not_false,Bool.not_true,bond]

omit [Fintype X] [DecidableEq X] in
theorem bond_sum {e : X ≃ Y} (k : Match e g h) :
    ∑ a, bond (e (g a true)) (e (g a false)) = ∑ b, bond (h b true) (h b false) := by
  obtain ⟨u,hu⟩ := k
  refine Fintype.sum_equiv u _ _ fun a => ?_
  rcases hu a with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂,bond_swap]

theorem rename_bond (e : X ≃ Y) (x y : X) :
    renameMat (renameSites (Digit 0) e) (bond x y) = bond (e x) (e y) := by
  simp only [bond,siteSpin,map_add,map_mul,rename_slot]

variable {e : X ≃ Y}

theorem Match.energy_map (k : Match e g h) (c : ℝ) :
    renameMat (renameSites (Digit 0) e) (energy c g) = energy c h := by
  rw [energy_eq,energy_eq,map_smul,map_sum]
  simp only [rename_bond,bond_sum k]

theorem Match.total (k : Match e g h) (c : ℝ) : totalZ c g = totalZ c h :=
  congrArg Complex.re (rename_partition _ (k.energy_map c))

theorem Match.num (k : Match e g h) (c : ℝ) (x y : X) :
    numerator c g x y = numerator c h (e x) (e y) := by
  rw [numerator,numerator,← rename_trace (renameSites (Digit 0) e),map_mul,
    rename_exp,k.energy_map,rename_bond]

theorem total_pos (hg : NoLoop g) (c : ℝ) : 0 < totalZ c g :=
  netZ_pos 0 c hg (neutral_paired _)

end Half
