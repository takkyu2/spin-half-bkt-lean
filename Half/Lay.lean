module

public import Half.Slant
public import Half.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit second lift, from the diagonal quotient to a square with twice the side. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {n : ℕ}

def upperCut (a : Rim n) := seamY a.1
abbrev TopSites (n : ℕ) := Mid n × Bool
abbrev TopEdges (n : ℕ) := Rim n × Bool

def port (a : TopEdges n) : TopSites n × Bool :=
  (((a.1.1.1,switchSheet (crossing a.1.1) a.1.2), switchSheet (upperCut a.1) a.2),a.1.1.2)

theorem sw_cancel (i t : Bool) : switchSheet i (switchSheet i t) = t := by
  cases i <;> simp [switchSheet]

def ports (n : ℕ) : TopEdges n ≃ TopSites n × Bool where
  toFun := port
  invFun z := (((z.1.1.1,z.2),switchSheet (crossing (z.1.1.1,z.2)) z.1.1.2),
    switchSheet (seamY (z.1.1.1,z.2)) z.1.2)
  left_inv a := by
    rcases a with ⟨⟨⟨x,d⟩,i⟩,j⟩
    simp [port,upperCut,sw_cancel]
  right_inv a := by
    rcases a with ⟨⟨⟨x,i⟩,j⟩,d⟩
    simp [port,upperCut,sw_cancel]

def lay (x : TopSites n) : Site (twice n) :=
  (glue x.1.1.1 (switchSheet x.2 x.1.2),glue x.1.1.2 x.2)

theorem lay_inj : Function.Injective (lay (n := n)) := by
  rintro ⟨⟨⟨x,y⟩,i⟩,j⟩ ⟨⟨⟨u,v⟩,k⟩,l⟩ h
  have hx : (x,switchSheet j i) = (u,switchSheet l k) := glue_inj (congrArg Prod.fst h)
  have hy : (y,j) = (v,l) := glue_inj (congrArg Prod.snd h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
  obtain ⟨rfl,he⟩ := Prod.mk.inj hx
  cases j <;> simp [switchSheet] at he <;> rw [he]

def laySites (n : ℕ) : TopSites n ≃ Site (twice n) :=
  Equiv.ofBijective lay ((Fintype.bijective_iff_injective_and_card _).mpr ⟨lay_inj,by
    simp only [TopSites,Mid,Fintype.card_prod,Fintype.card_bool,ZMod.card,side_twice]
    ring⟩)

def layEdges (n : ℕ) : TopEdges n ≃ Bond (twice n) :=
  (ports n).trans ((laySites n).prodCongr (Equiv.refl _))

theorem lay_match (n : ℕ) :
    Match (laySites n) (cover (slant n) upperCut) (gridNet (twice n) (twice n)) := by
  refine ⟨layEdges n,?_⟩
  rintro ⟨⟨⟨⟨x,y⟩,d⟩,i⟩,j⟩
  left
  refine ⟨?_,rfl⟩
  cases d
  · change (glue (x+1) (switchSheet j i),glue y j) =
      (glue x (switchSheet j (switchSheet (lastCoord x) i)) + 1,glue y j)
    have h (a b d : Bool) : switchSheet a (switchSheet b d) = switchSheet b (switchSheet a d) := by
      cases a <;> cases b <;> rfl
    rw [h,glue_next]
  change (glue x (switchSheet j i),glue (y+1) j) =
    (glue x (switchSheet (switchSheet (lastCoord y) j) (switchSheet (lastCoord y) i)),
      glue y (switchSheet (lastCoord y) j) + 1)
  rw [glue_next]
  cases h : lastCoord y <;> cases j <;> simp [switchSheet]

theorem pick (k : ℕ) (hk : k ≤ side n) :
    glue (k:Coord n) (decide (k = side n)) = (k:Coord (twice n)) := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp [glue]
  simp [glue,h.ne,ZMod.val_natCast_of_lt h]

theorem lay_top (a b : ℕ) (ha : 0 < a) (hs : a+b ≤ side n) :
    laySites n ((((↑(a+b:ℕ)),↑b),decide (a+b = side n)),false) =
      (↑(a+b:ℕ),(↑b:Coord (twice n))) := by
  change (glue _ (decide (a+b = side n)),glue (b:Coord n) false) = _
  rw [pick (a+b) hs]
  simp [glue,ZMod.val_natCast_of_lt (by omega : b < side n)]

end Half
