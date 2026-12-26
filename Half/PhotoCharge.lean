module

public import Half.Photo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The exact curl and support formulas on finite quotients. -/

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


def atTile (z : Photo a K m l) (i : Sites m l) := z i.1 i.2

variable (z : Photo a K m l) (i : Sites m l)

theorem pix_lift : pix z (lift i) = atTile z i :=
  congrArg (atTile z) (projected i)

theorem pix_step (b : Bool) : pix z (lift i + e b) = atTile z (i+Modes.dir b) :=
  congrArg (atTile z) (show project m l (lift i+e b) = i+Modes.dir b by
    rw [map_add,projected,project_e])

theorem angle_step (b : Bool) :
    angleAt b z i = see b (atTile z i) (atTile z (i+Modes.dir b)) := by
  change jump b (read (pix z (lift i))) (read (pix z (lift i+e b))) = _
  rw [pix_lift,pix_step]; rfl

omit [NeZero m] [NeZero l] in
theorem tally_sum (n : ℕ) (b : Bool) :
    tally n b z i = angleAt b z i - 4*∑ k ∈ range n, response k b z i :=
  (photo z).corrected_sum ..

theorem tally_curl (n : ℕ) :
    tally n false z i + tally n true z (i+Modes.dir false) -
    tally n false z (i+Modes.dir true) - tally n true z i = 4*(survivor n z i:ℝ) := by
  have he (b) : project m l (lift i + e b) = i+Modes.dir b := by
    rw [map_add,projected,project_e]
  rw [tally_eq z _ _ _ (he false),tally_eq z _ _ _ (he true)]
  exact (photo z).curl_corrected _ _

theorem tally_agree (h : k ≤ n) (b : Bool)
    (hu : ∀ j, Within (2*2^n) j i → survivor k z j = 0) :
    tally k b z i = tally n b z i := by
  unfold tally Scene.corrected
  rw [(photo z).fixed_if_empty h _ b]
  intro y hy
  rw [← survivor_eq z k y rfl]
  apply hu
  simpa only [projected] using (hy.within (m:=m) (l:=l))

omit [NeZero m] [NeZero l] in
theorem residue_support (h : k ≤ n) (hu : survivor n z i ≠ 0) : survivor k z i ≠ 0 :=
  ((photo z).remains h).support hu

theorem response_support (h : response k b z i ≠ 0) :
    ∃ j, Within (2*2^(k+1)) j i ∧ survivor k z j ≠ 0 := by
  unfold response at h
  obtain ⟨x,hx,h₁⟩ := Scene.layer_active (Int.cast_ne_zero.mp h)
  refine ⟨project m l x,?_,?_⟩
  · simpa only [projected] using (hx.within (m:=m) (l:=l))
  rwa [survivor_eq z k x rfl]

omit [NeZero m] [NeZero l] in
theorem response_bound (k : ℕ) (b : Bool) : |response k b z i| ≤ 32*(2^(k+1):ℝ)^4 := by
  unfold response
  exact_mod_cast (photo z).layer_bound k b (lift i)


end Vortex

end Sheet
end Half
