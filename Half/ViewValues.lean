module

public import Half.LayerSensor
public import Half.ViewWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Values collected by a full scan of the transfer test. -/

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


def offsetX (m w : ℕ) : ZMod m := (↑(mid w):ZMod m)+(↑(w/2:ℕ):ZMod m)

def cursor (m l w : ℕ) : Equiv.Perm (Sites m l) := Equiv.addRight (offsetX m w,0)

omit [NeZero m] [NeZero l] [NeZero w] in
theorem cursor_at (i : Sites m l) : cursor m l w i = (i.1+offsetX m w,i.2) := by
  change i + (offsetX m w,0) = _
  simp [Prod.ext_iff]

omit [NeZero w] in
theorem project_origin (i : Sites m l) : project m l (origin w i) = cursor m l w i := by
  rw [cursor_at]
  change ((↑(mid w + base w i.1):ZMod m),(↑(i.2.val:ℤ):ZMod l)) = _
  simp only [base,offsetX,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  congr 1
  abel

variable (z : Photo a K m l) (d : Bool) (i : Sites m l)

theorem eval_meter (hm : 4 ≤ m) :
    (meter a (Coins K)).eval d (dial K) z i =
      (spiral d z).link false (lift (cursor m l 2 i)) := by
  rw [spiral_link d z _ _ (project_origin i),Scene.link]
  have he (x : ℤ) (h₀ : 0 ≤ x) (h₁ : x < 2) :=
    (glimpse z d (w:=2) hm i.1 (x,(i.2.val:ℤ)) h₀ h₁).1
  have hu := he 0 le_rfl (by decide)
  have hv := he 1 (by decide) (by decide)
  simp only [photo,pix,Int.cast_zero,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val] at hu hv
  change jump false (read (view _ _ _ _ z 0 _)) (read (view _ _ _ _ z 1 _)) = _
  rw [hu,hv]
  have hh : origin 2 i + e false = (1+base 2 i.1,(i.2.val:ℤ)) := by
    simp [origin,e,axis,mid,add_comm]
  rw [hh]
  rfl

theorem eval_lens (b : Bool) (hm : span k*2 ≤ m) :
    (lens a K k b).eval d (dial K) z i =
      Scene.sample k b (atPoint (spiral d z) (origin (span k) i)) :=
  (view_frame z d hm i (wide' k)).sample_eq _

theorem eval_flat (b : Bool) (hm : span k*2 ≤ m) :
    (lens a K k b).eval false (dial K) z i =
      horizontal k b z (cursor m l (span k) i) := by
  rw [eval_lens _ _ _ _ hm,spiral_flat,← frame,sample_frame,project_origin]

theorem eval_layer (hm : span k*2 ≤ m) :
    (lens a K k false).eval d (dial K) z i =
      ((spiral d z).layer k false (lift (cursor m l (span k) i)):ℝ) := by
  rw [eval_lens _ _ _ _ hm,Scene.sample,ite_eq_right (by decide : ¬false=true),
    (shifted _ _).layer_eq,zero_add,spiral_layer d z _ _ _ (project_origin i)]


end Vortex

end Sheet
end Half
