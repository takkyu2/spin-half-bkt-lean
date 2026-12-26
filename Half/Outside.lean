module

public import Half.Photo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! For a distinct pair each end has a designated outside corner, even for adjacent faces. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


def aim (x : P) : Dir := (decide (0 ≤ x.1),decide (0 ≤ x.2))
def shot (x : P) (i : ℕ) : Move := ⟨x.1.natAbs,x.2.natAbs,i⟩

theorem shot_vec (x : P) (i : ℕ) : (shot x i).toP (aim x) = x := by
  have he (a : ℤ) : ray (decide (0 ≤ a)) a.natAbs = a := by
    by_cases h : 0 ≤ a
    · simp [h,ray,Int.natAbs_of_nonneg h]
    simp [h,ray,abs_of_neg (lt_of_not_ge h)]
  exact Prod.ext (he _) (he _)

theorem fit_shot (i : ℕ) (h : Near r x 0) : (shot x i).Fits r := by
  simp only [Near,abs_le,Prod.fst_zero,Prod.snd_zero,sub_zero] at h
  unfold Move.Fits shot; dsimp only; omega

theorem corner_injective : Function.Injective corner := by
  intro d f he
  rcases d with ⟨_|_,_|_⟩ <;> rcases f with ⟨_|_,_|_⟩ <;> simp [corner] at *

theorem offA (hx : x ≠ 0) (f : Dir) : corner (aim x) ≠ x+corner f := by
  by_contra h
  apply hx
  rcases f with ⟨_|_,_|_⟩ <;>
    simp [Prod.ext_iff,corner,aim] at h ⊢ <;> split_ifs at h <;> omega

theorem offB (hx : x ≠ 0) (f : Dir) : x+corner (opp (aim x)) ≠ corner f := by
  by_contra h
  apply hx
  rcases f with ⟨_|_,_|_⟩ <;>
    simp [Prod.ext_iff,corner,opp,aim] at h ⊢ <;> split_ifs at h <;> omega

def neighbours (z x : P) := (univ.image (fun d => z+corner d)) ∪
    (univ.image (fun d => (z+x)+corner d))

theorem neighbours_size (z x : P) : (neighbours z x).card ≤ 8 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ]
  decide

theorem neighbours_near (hx : Near r x 0) (h : y ∈ neighbours z x) : Near (r+1) y z := by
  rcases mem_union.mp h with h|h <;> obtain ⟨d,_,rfl⟩ := mem_image.mp h
  · exact (near_corner d _).upper (by omega)
  have ht : Near r (z+x) z := by simpa only [zero_add,add_comm x z] using hx.shift z
  exact (near_corner d _).join ht (by omega)

theorem neighbours_inj (hx : Near r x 0) (hm : (r+1)+(r+1) < m) (hl : (r+1)+(r+1) < l) :
    Set.InjOn (project m l) ↑(neighbours z x) :=
  fun _ hy _ ht he => ((neighbours_near hx hy).plus (neighbours_near hx ht).symm).same hm hl he


end Vortex

end Sheet
end Half
