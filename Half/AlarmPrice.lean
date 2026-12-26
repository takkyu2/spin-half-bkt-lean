module

public import Half.AlarmWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Pay for a single row by a joint test of separated sites on a dyadic torus, then a two-term Hölder estimate. -/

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


theorem costs_pair {Ω : Type} [Fintype Ω] {P : Mass Ω} {X Y Z : Ω → ℝ}
    (hx : P.Cost X C) (hy : P.Cost Y C) (he : ∀ z, Z z = X z / 2 + Y z / 2) :
    P.Cost Z C := by
  refine P.holder (fun _ : Bool => 1/2) (fun _ => by norm_num)
    (by rw [Fintype.sum_bool]; norm_num)
    (fun b => if b then X else Y) (fun _ => C) (fun b => by cases b; exact hy; exact hx) ?_ ?_
  · intro z; rw [Fintype.sum_bool,he]
    simp only [Bool.false_eq_true,↓reduceIte]
    exact le_of_eq (by ring)
  rw [Fintype.sum_bool]; exact le_of_eq (by ring)

theorem alarm_row_cost (hs : Sparse hr K n) (dm : Dyad m) (dl : Dyad l)
    (hh : gapSize n ≤ l) (h : m = widthAt n*v) (y : ZMod l) :
    (prob hr m l (Label K)).Cost
      (fun z => ∑ i, rate ρ n * Mass.bit (active n (hub h i y) z))
      (shape ρ m l + v) := by
  have hm : gapSize n ≤ m := by
    have ht := Nat.le_mul_of_pos_right (widthAt n) (NeZero.pos v)
    unfold widthAt at *
    omega
  have hh' : Rare (prob hr m l (Label K)) (active n) (gapSize n) (shape ρ m l) (rate ρ n) :=
    hs dm dl hm hh
  have he := Mass.rare (prob hr m l (Label K)) (fun i => active n (hub h i y)) univ (fun _ => rate ρ n)
    (C:=shape ρ m l) (d:=rate ρ n) (fun t _ => hh'.subset _ (hub_spread h y) t)
  simpa [ZMod.card] using he

theorem alarm_word_cost (hs : Sparse hr K n) (dm : Dyad m) (dl : Dyad l)
    (hh : gapSize n ≤ l) (h : m = widthAt n*(2*j)) (hy : Inside (reach n+1) l y₀) :
    (prob hr m (l*2) (Label K)).Cost (roll h (left K) (twin (top K) (siren ρ n y₀)))
      (shape ρ m (l*2) + (↑(2*j:ℕ):ℝ)) := by
  have he := alarm_row_cost hs dm (dl.mul Dyad.two) (by omega) h
  refine costs_pair (he (lowerRow y₀)) (he (upperRow y₀)) ?_
  intro z
  rw [roll_eq]
  simp only [alarm_twin h z _ hy,sum_add_distrib,sum_div]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring


end Vortex

end Sheet
end Half
