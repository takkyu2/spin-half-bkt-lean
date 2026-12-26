module

public import Half.Graph
public import QXY.BoxPair
public import QXY.EqualG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coordinate mirror at the bond from −1 to 0 on a torus of arbitrary parity. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open NormedSpace Matrix

variable {n p : ℕ}

theorem square_num (c : ℝ) (x y : Site n) :
    numerator c (gridNet n n) x y = equalCorr 0 c x y * part 0 n c := by
  change (exp (boxGen 0 c n n) * bond x y).trace.re = _
  rw [boxGen_square,← complexify_exp,bond,site_spin_up,site_spin_down,
    site_spin_up,site_spin_down,← map_mul,← map_mul,← map_add,← map_mul,
    complexify_trace,Complex.ofReal_re,mul_add,trace_add,equal_pair]
  change (evol 0 n c * (lower 0 x * raise 0 y)).trace +
    (evol 0 n c * pair 0 x y).trace = _
  rw [pm_flip,two_mul]

theorem square_total (c : ℝ) (n : ℕ) : totalZ c (gridNet n n) = part 0 n c := by
  change (exp (boxGen 0 c n n)).trace.re = _
  rw [boxGen_square,← complexify_exp,complexify_trace,Complex.ofReal_re]
  rfl

def flipX (x : Coord n) : Coord n := -1-x

theorem flip_val (x : Coord n) : (flipX x).val = side n - (x.val+1) := by
  have hx := x.val_lt
  have he : flipX x = ((side n - (x.val+1):ℕ) : Coord n) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_add,Nat.cast_one,
      ZMod.natCast_zmod_val,flipX]
    abel
  rw [he,ZMod.val_natCast_of_lt (by omega)]

@[simp] theorem flip_twice (x : Coord n) : flipX (flipX x) = x := by
  unfold flipX; abel

def axisFold (n p : ℕ) : Fold (Rect n p) where
  r x := (flipX x.1,x.2)
  inside x := 2*x.1.val+1 < side n
  inv x := by simp
  disjoint x := by
    simp only [flip_val]
    have := x.1.val_lt
    omega
  either x := by
    simp only [flip_val]
    have := x.1.val_lt
    by_cases h : 2*x.1.val+1 = side n
    · right; right
      exact Prod.ext (ZMod.val_injective _ (by rw [flip_val]; omega)) rfl
    omega

def flipEdge (a : Edge n p) : Edge n p :=
  if a.2 then ((flipX a.1.1,a.1.2),true) else ((flipX (a.1.1+1),a.1.2),false)

@[simp] theorem flip_step (x : Coord n) : flipX (x+1)+1 = flipX x := by
  unfold flipX; abel

theorem edge_invol : Function.Involutive (flipEdge (n := n) (p := p)) := by
  rintro ⟨⟨x,y⟩,_|_⟩ <;> simp [flipEdge]

theorem flip_match (n p : ℕ) : Match (axisFold n p).reflection (gridNet n p) (gridNet n p) := by
  refine ⟨⟨flipEdge,flipEdge,edge_invol,edge_invol⟩,?_⟩
  rintro ⟨⟨x,y⟩,_|_⟩
  · right
    exact ⟨rfl,Prod.ext (flip_step x).symm rfl⟩
  left
  exact ⟨rfl,rfl⟩

end Half
