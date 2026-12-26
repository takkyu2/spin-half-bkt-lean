module

public import Half.HalfData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Complete bond reflections through every edge of an even rectangular torus. -/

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


def Cuts (g : Net E X) (e : E) :=
  ∃ f : Fold X, f.Valid g ∧ Complete f ∧ Split f (g e false) (g e true)

def shift (f : Fold Y) (a : X ≃ Y) : Fold X where
  r x := a.symm (f.r (a x))
  inside x := f.inside (a x)
  inv x := by simp [f.inv]
  disjoint x hx := by simpa using f.disjoint _ hx
  either x := by
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_eq]
    exact f.either _

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype E] in
theorem translate {D : Type} {g : Net E X} {h : Net D Y} (a : X ≃ Y) (u : E ≃ D)
    (hu : ∀ i b, a (g i b) = h (u i) b) (e : E) (hc : Cuts h (u e)) : Cuts g e := by
  obtain ⟨f,⟨⟨v,hv⟩,ha⟩,hh,hs⟩ := hc
  refine ⟨shift f a,⟨⟨(u.trans v).trans u.symm,?_⟩,?_⟩,?_,?_⟩
  · intro i
    change (a.symm (f.reflection (a (g i true))) = _ ∧
      a.symm (f.reflection (a (g i false))) = _) ∨
      (a.symm (f.reflection (a (g i true))) = _ ∧
      a.symm (f.reflection (a (g i false))) = _)
    simp only [Equiv.symm_apply_eq,hu,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact hv (u i)
  · intro i
    simp only [Fold.Allowed,shift,Equiv.apply_symm_apply,Equiv.symm_apply_eq,hu]
    exact ha _
  · intro x
    simp only [shift,Equiv.apply_symm_apply]
    exact hh _
  simp only [Split,shift,hu]
  exact hs

theorem first_cut (h : Even (side n)) (e : Edge n p)
    (h₀ : e.1.1 + 1 = 0) (hi : e.2 = false) : Cuts (gridNet n p) e := by
  refine ⟨axisFold n p,axis_valid ..,?_,?_⟩
  · rintro ⟨x,y⟩
    simp only [axisFold,flip_val]
    have := x.val_lt
    obtain ⟨k,hk⟩ := h
    omega
  have hx : e.1.1 = -1 := eq_neg_iff_add_eq_zero.mpr h₀
  have h' : (-1 : Coord n).val = side n - 1 := by simp
  simp only [Split,gridNet,rectTip,hi,axisFold,Bool.false_eq_true,ite_false,ite_true,hx,
    h',neg_add_cancel,ZMod.val_zero]
  unfold side; omega

theorem horizontal (h : Even (side n)) (e : Edge n p) (hi : e.2 = false) :
    Cuts (gridNet n p) e := by
  let a := (Equiv.addRight (-(e.1.1+1))).prodCongr (Equiv.refl (Coord p))
  let u := a.prodCongr (Equiv.refl Bool)
  refine translate (h := gridNet n p) a u ?_ e (first_cut h _ ?_ hi)
  · rintro ⟨⟨x,y⟩,_|_⟩ (_|_) <;> simp [a,u,gridNet,rectTip]; abel
  change e.1.1 + (-(e.1.1+1)) + 1 = 0
  abel

theorem every (h : Even (side n)) (k : Even (side p)) (e : Edge n p) :
    Cuts (gridNet n p) e := by
  by_cases he : e.2 = false
  · exact horizontal h e he
  refine translate (h := gridNet p n) (Equiv.prodComm _ _) (swapEdge n p) ?_ e
    (horizontal k _ (by simp [swapEdge,show e.2 = true by simpa using he]))
  rintro ⟨⟨x,y⟩,_|_⟩ (_|_) <;> rfl

end Polar
end Half
