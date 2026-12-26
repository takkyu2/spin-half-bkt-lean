module

public import Half.Outside
public import Half.RandomWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! An explicit compatible word of at most eight bits forces a specified displacement. -/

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


def keys (m l : ℕ) (z x : P) (i : Fin K) : Finset (Key m l K) :=
  (neighbours z x).image fun y => (project m l y,i)

def target (z x : P) (q : Key m l K) :=
  decide (q.1 = project m l (z+corner (aim x)) ∨
    q.1 = project m l ((z+x)+corner (opp (aim x))))

omit [NeZero m] [NeZero l] in
theorem miss_word (Z : Photo a K m l) (i : Fin K)
    (h : ¬ Dark (keys m l z x i) (target z x) Z)
    (hu : Set.InjOn (project m l) ↑(neighbours z x)) (y : P)
    (hy : y ∈ neighbours z x) :
    (photo Z).light i y = decide (y = z+corner (aim x) ∨ y = (z+x)+corner (opp (aim x))) := by
  have ht := (not_not.mp h) (project m l y,i) (mem_image_of_mem _ hy)
  have h₁ : z+corner (aim x) ∈ neighbours z x :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have h₂ : z+x+corner (opp (aim x)) ∈ neighbours z x :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  change ticket (pix Z y).2.2 i = _
  rw [ticket,dite_eq_left i.isLt]
  change coin Z (project m l y,i) = _
  rw [ht]
  simp only [target,hu.eq_iff hy h₁,hu.eq_iff hy h₂]

omit [NeZero m] [NeZero l] in
theorem force_offer (Z : Photo a K m l) (i : Fin K)
    (h : ¬ Dark (keys m l z x i) (target z x) Z)
    (hu : Set.InjOn (project m l) ↑(neighbours z x)) (hx : x ≠ 0) :
    accepts (photo Z).light (shot x i) z (aim x) := by
  unfold accepts
  rw [shot_vec]
  constructor
  · intro f
    have he : z+corner f ≠ z+x+corner (opp (aim x)) := by
      rw [add_assoc]; exact mt add_left_cancel (Ne.symm (offB hx f))
    change (photo Z).light i _ = _
    rw [miss_word Z i h hu _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))]
    simp [he,corner_injective.eq_iff]
  intro f
  have he : z+x+corner f ≠ z+corner (aim x) := by
    rw [add_assoc]; exact mt add_left_cancel (Ne.symm (offA hx f))
  change (photo Z).light i _ = _
  rw [miss_word Z i h hu _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))]
  simp [he,corner_injective.eq_iff]

omit [NeZero m] [NeZero l] in
theorem finish_pair (Z : Photo a K m l) (i : Fin K)
    (h : ¬ Dark (keys m l z x i) (target z x) Z)
    (hm : (2^j+1)+(2^j+1) < m) (hl : (2^j+1)+(2^j+1) < l)
    (hx : Near (2^j) x 0) (hi : i.val < 2^j) (hj : 0 < j) :
    Alike ((photo Z).residue j z) ((photo Z).residue j (z+x)) := by
  by_cases he : x = 0
  · rw [he,add_zero]; unfold Alike; omega
  have ha := force_offer Z i h (neighbours_inj hx hm hl) he
  have ht := resolved_in (photo Z).initial (enough (fit_shot _ hx) hi hj) ha
  rwa [shot_vec] at ht


end Vortex

end Sheet
end Half
