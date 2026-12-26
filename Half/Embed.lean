module

public import Half.Island
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Embed the short coordinate in the long torus. The potential vanishes at the extra seam. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


variable {a k : ℕ} {u : ℝ}

def place (p : ℕ) (x : Rect n p) : Site p := (x.1.val,x.2)
def stretch (p : ℕ) (e : Edge n p) : Edge p p := (place p e.1,e.2)
def hub (p k : ℕ) : Site p := (k,k)
def mesa (n p a k : ℕ) (u : ℝ) : Rect n p → ℝ := plateau (hub p k) a k u ∘ place p

theorem stretch_inj (hp : side n ≤ side p) : Function.Injective (stretch (n := n) p) := by
  rintro ⟨⟨x,y⟩,b⟩ ⟨⟨z,w⟩,d⟩ h
  simp only [stretch,place,Prod.mk.injEq] at h
  obtain ⟨⟨h,rfl⟩,rfl⟩ := h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (x.val_lt.trans_le hp),ZMod.val_natCast_of_lt (z.val_lt.trans_le hp)] at he
  rw [← ZMod.natCast_zmod_val x,he,ZMod.natCast_zmod_val]

theorem radial_ge {x : ℕ} (hk : 0 < k) (hx : 2*k ≤ x) (hp : x ≤ side p) :
    k ≤ rad ((x:Coord p) - (k:Coord p)) := by
  rw [← Nat.cast_sub (by omega),rad,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem zero_far (ha : a < k) (hu : 0 ≤ u) {x : Site p} (hx : k ≤ R (x - hub p k)) :
    plateau (hub p k) a k u x = 0 := by
  rw [plateau,shellField,min_eq_left hx,max_eq_right,sub_self]
  exact mul_le_mul_of_nonneg_left (harmonic_strict.monotone ha.le) hu

theorem zero_seam (ha : a < k) (hu : 0 ≤ u) {x : ℕ} (hx : 2*k ≤ x) (hp : x ≤ side p)
    (y : Coord p) : plateau (hub p k) a k u (x,y) = 0 :=
  zero_far ha hu (le_max_of_le_left (radial_ge (by omega) hx hp))

theorem stretch_slope (ha : a < k) (hu : 0 ≤ u) (hn : 2*k ≤ side n)
    (hp : side n ≤ side p) (e : Edge n p) :
    slope (gridNet n p) (mesa n p a k u) e =
    slope (gridNet p p) (plateau (hub p k) a k u) (stretch p e) := by
  rcases e with ⟨⟨x,y⟩,_|_⟩
  · simp only [slope,gridNet,stretch,mesa,place,Function.comp_apply,rectTip,Bool.false_eq_true,
      ite_true,ite_false,plus_one_val]
    split
    · rename_i h
      rw [← Nat.cast_one,← Nat.cast_add,h,zero_seam ha hu hn hp, Nat.cast_zero,
        ← ZMod.natCast_self (side p),zero_seam ha hu (hn.trans hp) le_rfl]
    rw [Nat.cast_add,Nat.cast_one]
  rfl

theorem mesa_bounds (ha : a < k) (hu : 0 ≤ u) (hu' : u ≤ 1) (hn : 2*k ≤ side n)
    (hp : side n ≤ side p) :
    (∀ e, |slope (gridNet n p) (mesa n p a k u) e| ≤ 1) ∧
    ∑ e, slope (gridNet n p) (mesa n p a k u) e ^ 2 ≤ 8*u^2 * harmonicSum k := by
  simp only [stretch_slope ha hu hn hp]
  refine ⟨fun e => (local_step _ _ _ _ _).trans (shell_bound k hu hu' _),?_⟩
  refine le_trans ?_ (local_energy (hub p k) a k u)
  rw [← sum_image (f := fun e => slope (gridNet p p) (plateau (hub p k) a k u) e ^ 2) (stretch_inj hp).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)


end Mix
end Half
