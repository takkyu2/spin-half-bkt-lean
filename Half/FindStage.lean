module

public import Half.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A terminal stage at every large aspect-bounded rectangle. The order of choices is temperature, width and then a scale with a bounded relative remainder. -/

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

omit [NeZero m] in
theorem choose_height (hX : threshold a n ≤ X) (hp : side p ≤ X) (hp' : X ≤ 2*side p)
    (hm : a*m ≤ X) (hm' : X ≤ 2*(a*m)) :
    ∃ l : ℕ, Dyad l ∧ 8*anchor a n ≤ l ∧ l ≤ m ∧ m ≤ 16*l ∧ 2*(a*l) ≤ side p := by
  have ha := NeZero.pos a
  have ht : a*(64*anchor a n) ≤ X := (Nat.mul_le_mul_left _ (threshold_room a n)).trans hX
  rw [mul_left_comm a] at ht
  have hw : a ≤ a*anchor a n := Nat.le_mul_of_pos_right _ (by unfold anchor scale tier; positivity)
  obtain ⟨l,hl,he,hf⟩ := Dyad.lower (by omega : 2*a ≤ side p) (by omega)
  rw [mul_assoc] at he hf
  refine ⟨l,hl,?_,?_,?_,he⟩
  · apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_left_comm a]; omega
  · exact (mul_le_mul_iff_right₀ ha).mp (by omega)
  · apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_left_comm a]; omega

theorem find_stage (hc : cold ρ a) (hX : threshold a n ≤ X) (hu : X < threshold a (n+1))
    (hn : ρ ≤ n) (hp : side p ≤ X) (hp' : X ≤ 2*side p) :
    ∃ m l : ℕ, 0 < m ∧ Stage ρ a n m l p ∧ a*m ≤ X ∧ 2*n*(X-a*m) ≤ a*m := by
  obtain ⟨m,hm,hd,he,hf,hs⟩ := choose_width hX
  obtain ⟨l,hl,hw,h₁,h₂,h₃⟩ := choose_height hX hp hp' he hf
  have ha : a ≤ n := by exact_mod_cast (a_cost hc).trans hn
  refine ⟨m,l,hm,⟨hl,hw,h₁,h₂,h₃,hp.trans hf,hd,hn,?_⟩,he,hs⟩
  exact volume_bound ha (he.trans_lt hu) h₁

omit [NeZero l] in
theorem Stage.half_width (H : Stage ρ a n m l p) :
    ∃ t : ℕ, a*m = 2*side t ∧ Even (side t) := by
  obtain ⟨j,hj,he⟩ := H.blocks
  have h₁ : 4 ≤ 8*(a*j) := by have := Nat.mul_pos (NeZero.pos a) hj; omega
  have h₂ : side (8*(a*j)-4) = 8*(a*j) := Nat.sub_add_cancel h₁
  exact ⟨8*(a*j)-4,by rw [he,h₂]; ring,by rw [h₂]; exact (by decide : Even 8).mul_right _⟩


end Vortex

end Sheet
end Half
