module

public import Half.WholeData
public import Half.AllCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removal of the field by two extremal choices over a finite alphabet. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


variable {g : Net E X}

omit [DecidableEq X] in
theorem best {S : Finset ℝ} (hs : 0 ∈ S) (u w : Data X → ℝ) :
    ∃ v : Data X, (∀ x y, v x y ∈ S) ∧
      (∀ t : Data X, (∀ x y, t x y ∈ S) → u t ≤ u v) ∧
      ∀ t : Data X, (∀ x y, t x y ∈ S) → u t = u v → w v ≤ w t := by
  let P := univ.image (fun a : X → X → S => (fun x y => (a x y).val))
  have hp (t : Data X) : t ∈ P ↔ ∀ x y, t x y ∈ S := by
    unfold P; rw [mem_image]
    constructor
    · rintro ⟨a,_,rfl⟩ x y
      exact (a x y).property
    intro h
    exact ⟨fun x y => ⟨_,h x y⟩,mem_univ _,rfl⟩
  obtain ⟨a,ha,hu⟩ := exists_max_image P u
    ⟨fun _ _ => 0,(hp _).mpr (fun _ _ => hs)⟩
  let L := P.filter fun t => u t = u a
  obtain ⟨v,hv,hw⟩ := exists_min_image L w ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
  exact ⟨v,(hp v).mp h₁,fun t ht => (hu t ((hp _).mpr ht)).trans_eq h₂.symm,
    fun t ht he => hw _ (mem_filter.mpr ⟨(hp _).mpr ht,he.trans h₂⟩)⟩

theorem reduce (h : ∀ e, Cuts g e) (hr : 0 ≤ r) (w : Data X) :
    score g r w ≤ (exp (r • exchange g)).trace := by
  let S := insert (0:ℝ) (univ.image fun t : X × X => w t.1 t.2)
  have hs : 0 ∈ S := mem_insert_self ..
  obtain ⟨v,hv,hm,hu⟩ := best hs (score g r) (volume g)
  have hz (e : E) : diff v (g e false) (g e true) = 0 := by
    by_contra hn
    obtain ⟨f,hf,hc,he⟩ := h e
    have ht := joint_score hf hc v hr
    have hl := volume_decreases hf hc v e he hn
    have h₀ := finite_source hv hs f false
    have h₁ := finite_source hv hs f true
    have ha := hm _ h₀
    have hb := hm _ h₁
    have h₀' := hu _ h₀ (by linarith only [ht,ha,hb])
    have h₁' := hu _ h₁ (by linarith only [ht,ha,hb])
    linarith only [hl,h₀',h₁']
  have hw : ∀ x y, w x y ∈ S := fun x y =>
    mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)
  have he : wired g v = exchange g := by simp [wired,term,hz,zero_field,exchange]
  exact (hm w hw).trans_eq (by rw [score,he])

end Polar
end Half
