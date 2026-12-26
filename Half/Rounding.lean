module

public import Half.ThresholdIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Choose a nearby aligned width, paying a relative loss at most the reciprocal of twice the level. -/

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
variable {p : ℕ} {q : ℝ}


variable {X P' N : ℕ}

theorem choose_width (hX : threshold a n ≤ X) :
    ∃ m : ℕ, 0 < m ∧ 16*gapSize n ∣ m ∧ a*m ≤ X ∧ X ≤ 2*(a*m) ∧
      2*n*(X-a*m) ≤ a*m := by
  let W := 16*gapSize n
  let m := W*(X/(a*W))
  have hw : 0 < W := by unfold W; positivity
  have hh : 0 < a*W := Nat.mul_pos (NeZero.pos a) hw
  have he : a*m ≤ X := by unfold m; rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have ht : X-a*m < a*W := by
    have ht := Nat.mod_add_div X (a*W)
    have hv := Nat.mod_lt X hh
    rw [mul_assoc] at ht
    change X%(a*W) + a*m = X at ht
    omega
  have hs : W ≤ 16*anchor a n :=
    Nat.mul_le_mul_left _ ((gap_mesh n).le.trans (mesh_anchor _ _))
  have hp : a*(64*anchor a n) ≤ X := (Nat.mul_le_mul_left _ (threshold_room a n)).trans hX
  have hu := Nat.mul_le_mul_left a hs
  rw [mul_left_comm a] at hp
  rw [mul_left_comm a 16 (anchor a n)] at hu
  have hb : a*anchor a n ≤ a*m := by omega
  refine ⟨m,?_,⟨_,rfl⟩,he,by omega,?_⟩
  · have hm : 0 < a*m := hh.trans_le (by omega)
    exact Nat.pos_of_mul_pos_left hm
  exact (Nat.mul_le_mul_left (2*n) ht.le).trans (le_trans
    (show 2*n*(a*W) ≤ a*anchor a n by
      rw [show 2*n*(a*W)=a*(32*n*gapSize n) by unfold W; ring]
      exact Nat.mul_le_mul_left _ (gap_budget a n)) hb)

omit [NeZero m] [NeZero l] in
theorem volume_bound (ha : a ≤ n) (hw : a*m < threshold a (n+1)) (hl : l ≤ m) :
    (m:ℝ)*l ≤ Real.exp (10^6*n) := by
  have hn := NeZero.pos a
  have hu := (Nat.mul_lt_mul_left hn).mp hw
  have ht : scale a (n+1) ≤ 2^(n+(n+1+20)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (ha.trans (Nat.lt_two_pow_self.le))
  have h : m*l ≤ 2^(10^6*n) := by
    refine (Nat.mul_le_mul (le_refl m) hl).trans ?_
    rw [← sq]
    refine (Nat.pow_le_pow_left (hu.le.trans (Nat.pow_le_pow_left ht 1024)) 2).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := two_exp (10^6*n)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  exact (show (m:ℝ)*l ≤ 2^(10^6*n) by exact_mod_cast h).trans he


end Vortex

end Sheet
end Half
