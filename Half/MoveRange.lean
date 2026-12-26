module

public import Half.IntegerCurl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Deterministic range bounds and support of the integer correction. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


def Coincide (s : ℕ) (z : P) (L M : Lights) (q p : Field) :=
  ∀ x, Near s x z → q x = p x ∧ ∀ i, L i x = M i x

theorem Coincide.shrink {t : ℕ} (u : Coincide s z L M q p) (hx : Near t x z)
    (he : r+t ≤ s) : Coincide r x L M q p := fun _ hh => u _ (hh.join hx he)

theorem Coincide.same (u : Coincide r x L M q p) : q x = p x := (u x (.self ..)).1

theorem Coincide.vote (u : Coincide 1 x L M q p) (h : Move) (d : Dir) :
    offers L h x d ↔ offers M h x d := by
  unfold offers
  exact forall_congr' fun f => by rw [(u _ (near_corner f x)).2]

theorem Coincide.pin_eq (u : Coincide (r+1) x L M q p) (hh : h.Fits r) (d : Dir) :
    pin L q h x d = pin M p h x d := by
  have he := u.shrink (h.near d hh x) (show 1+r ≤ r+1 by omega)
  have ht : accepts L h x d ↔ accepts M h x d := by
    simp only [accepts,(u.shrink (.self x 0) (by omega : 1+0 ≤ r+1)).vote,he.vote]
  by_cases ha : accepts L h x d
  · simp [pin,ha,ht.mp ha,u.same,he.same]
  simp [pin,ha,mt ht.mpr ha]

theorem Coincide.advance_eq (u : Coincide (2*r+1) x L M q p) (hh : h.Fits r) :
    advance L q h x = advance M p h x := by
  unfold advance
  refine congrArg₂ (· - ·) u.same (sum_congr rfl fun d _ => ?_)
  rw [(u.shrink (.self x 0) (by omega : r+1+0 ≤ 2*r+1)).pin_eq hh,
    (u.shrink (h.near d hh x) (by omega : r+1+r ≤ 2*r+1)).pin_eq hh]

theorem near_knee (b : Bool) (d : Dir) (x : P) (hh : h.Fits r) :
    Near r (x-knee b h d) x := by
  unfold knee
  split
  · rw [sub_zero]; exact .self ..
  have hu := near_axis (!b) (x-leg (!b) h d) (i:=ray (signAt (!b) d) (sizeAt (!b) h))
    (by rw [ray_size]; exact_mod_cast sizeAt_le (!b) hh : _ ≤ (r:ℤ))
  simpa only [leg,sub_add_cancel] using hu.symm

theorem stream_same (hh : h.Fits r)
    (hu : ∀ y, Near (2*r) y x → ∀ d, pin L q h y d = pin M p h y d) (b : Bool) :
    stream L q h b x = stream M p h b x := by
  refine sum_congr rfl fun d _ => line_eq _ _ _ fun z hz =>
    hu _ ((near_knee b d z hh).join hz (by have := sizeAt_le b hh; omega)) d

theorem Coincide.erase_eq (u : Coincide (3*r+1) x L M q p) (hh : h.Fits r) (b : Bool) :
    erase L q h b x = erase M p h b x := by
  have he := stream_same hh (fun y hy =>
    (u.shrink hy (by omega : r+1+2*r ≤ 3*r+1)).pin_eq hh)
  unfold erase
  rw [he,he]

theorem erase_null (L : Lights) (hh : h.Fits r)
    (hu : ∀ y, Near (2*r) y x → q y = 0) (b : Bool) : erase L q h b x = 0 := by
  have he := stream_same (x:=x) (L:=L) (M:=L) (q:=q) (p:=0) hh (fun y hy d => by
    unfold pin; split <;> simp [hu y hy])
  unfold erase; rw [he,he]
  simp [stream,line,traffic,pin]


end Vortex

end Sheet
end Half
