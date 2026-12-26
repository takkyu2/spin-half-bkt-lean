module

public import Half.Put
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation edges and the placement of fields with disjoint tails. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes


abbrev Mesh (X : Type) := Bool → Equiv.Perm X
def links (T : Mesh X) : Net (X × Bool) X := fun e t => if t then T e.2 e.1 else e.1

def movesRect (n p : ℕ) : Mesh (Rect n p) := fun b =>
  Equiv.addRight (if b then (0,1) else (1,0))

theorem rect_links (n p : ℕ) : links (movesRect n p) = gridNet n p := by
  funext e t
  rcases e with ⟨⟨x,y⟩,b⟩
  cases t <;> cases b <;> simp [links,movesRect,gridNet,rectTip]

def launch (j : Y ↪ X) (v : Bool → Y → ℝ) (e : X × Bool) := put j (v e.2) e.1

omit [Fintype X] [Fintype U] in
theorem Exclusive.launch {j : U → Y ↪ X} (h : Exclusive j) (v : U → Bool → Y → ℝ) :
    Separate (fun u => Polar.launch (j u) (v u)) := by
  intro e u w huw
  by_contra hn
  obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨y,hy⟩ := put_support hy
  obtain ⟨z,hz⟩ := put_support hz
  exact huw (h _ _ y z (hy.trans hz.symm))

omit [DecidableEq X] in
theorem over_edges {A : Type} [AddCommMonoid A] (F : X × Bool → A) :
    ∑ e, F e = ∑ b, ∑ x, F (x,b) := by rw [Fintype.sum_prod_type,sum_comm]

theorem cost_launch (j : Y ↪ X) (v : Bool → Y → ℝ) :
    cost (launch j v) = (∑ b, ∑ y, v b y ^2) / 2 := by
  rw [cost,over_edges]
  simp only [launch,put_norm]

def spins (j : Y ↪ X) (i : State X) (y : Y) := spinValue (j y) i
def exits (T : Mesh X) (j : Y ↪ X) (i : State X) (b : Bool) (y : Y) :=
  spinValue (T b (j y)) i

theorem drive_launch (T : Mesh X) (j : Y ↪ X) (v : Bool → Y → ℝ) (i : State X) :
    drive (links T) (launch j v) i =
      ∑ b, ∑ y, v b y * (spins j i y - exits T j i b y) := by
  rw [drive,over_edges]
  simp only [launch,links,Bool.false_eq_true,↓reduceIte,put_sum,exits,spins]

theorem test_put (j : Y ↪ X) (v : Y → ℝ) (i : State X) :
    test (put j v) i = ∑ y, v y * spins j i y := put_sum j v (fun x => spinValue x i)

theorem charge_split (T : Mesh X) (ρ : M X) (v : X → ℝ) :
    charge (links T) ρ v =
    ∑ b, ∑ x, ((v x^2 + v (T b x)^2)/2 * read ρ (flipPair x (T b x)) +
      v x * v (T b x) * read ρ (zz x (T b x))) := by
  rw [charge,over_edges]
  simp only [links,Bool.false_eq_true,↓reduceIte,lead,read_add,read_smul]

end Polar
end Half
