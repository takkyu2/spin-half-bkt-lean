module

public import Half.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Small neighbourhoods and their projections to the torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


abbrev Sites := Modes.R

def project (m l : ℕ) : P →+ Sites m l where
  toFun z := (z.1,z.2)
  map_add' := by intro x y; simp
  map_zero' := by simp

theorem project_e (m l : ℕ) (b : Bool) : project m l (e b) = Modes.dir b := by
  cases b <;> simp [project,e,axis,Modes.dir]

def lift (i : Sites m l) : P := (i.1.val,i.2.val)

theorem projected [NeZero m] [NeZero l] (i : Sites m l) : project m l (lift i) = i := by simp [project,lift]

def Within (r : ℕ) (i j : Sites m l) :=
  ∃ x, Near r x 0 ∧ i = j + project m l x

variable {i u v : Sites m l}

theorem near_diff : Near r (x-y) 0 ↔ Near r x y := by simp [Near]

theorem Near.within (h : Near r x y) : Within r (project m l x) (project m l y) :=
  ⟨x-y,near_diff.mpr h,by rw [map_sub,add_sub_cancel]⟩

theorem Within.self (i : Sites m l) (r : ℕ) : Within r i i :=
  ⟨0,.self ..,by simp⟩

theorem Within.upper (h : Within r i u) (he : r ≤ s) : Within s i u := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,hx.upper he,rfl⟩

theorem Within.symm (h : Within r i u) : Within r u i := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨-x,?_,by simp⟩
  simpa using near_diff.mpr hx.symm

theorem Within.shift (h : Within r i u) (v : Sites m l) : Within r (i+v) (u+v) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,hx,add_right_comm ..⟩

theorem Within.plus (h : Within r i u) (hh : Within s u v) : Within (r+s) i v := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := hh
  exact ⟨x+y,by simpa using hx.add hy,by rw [map_add]; abel⟩

theorem Within.join (h : Within r i u) (hh : Within s u v) (he : r+s ≤ t) :
    Within t i v := (h.plus hh).upper he

theorem Within.swap (h : Within r i u) : Within r i.swap u.swap := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x.swap,hx.swap,rfl⟩

theorem near_int {x y : ℤ} (h : |x-y| ≤ r) (hm : r < m) (he : (x:ZMod m) = y) :
    x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  rw [abs_le] at h
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

theorem Near.same (h : Near r x y) (hm : r < m) (hl : r < l) (he : project m l x = project m l y) :
    x = y :=
  Prod.ext (near_int h.1 hm (congrArg Prod.fst he)) (near_int h.2 hl (congrArg Prod.snd he))

def disc (r : ℕ) := Icc (-(r:ℤ)) (↑r) ×ˢ Icc (-(r:ℤ)) (↑r)

theorem in_disc : x ∈ disc r ↔ Near r x 0 := by
  simp [disc,Near,abs_le]

theorem disc_size (r : ℕ) : (disc r).card = (2*r+1)^2 := by
  rw [disc,card_product,Int.card_Icc,← sq]
  congr 1
  omega

def ball (r : ℕ) (i : Sites m l) := (disc r).image (fun x => i+project m l x)

theorem in_ball : u ∈ ball r i ↔ Within r u i := by
  simp only [ball,mem_image,in_disc,Within,eq_comm]

theorem ball_size (r : ℕ) (i : Sites m l) : (ball r i).card ≤ (2*r+1)^2 :=
  card_image_le.trans (disc_size _).le


end Vortex

end Sheet
end Half
