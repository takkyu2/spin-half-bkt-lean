module

public import Half.ArcSeam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Folding a single seam without imposing any parity condition on either side. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


variable {f : Fold X} {x y : X} {n p : ℕ}

theorem cross (hx : f.inside x) : Acts f poles (fun _ => 1 + bond x (f.r x)) := by
  have h (b) := total_act (f := f) x b pole
  have k := (((h false).mul (h true)).add ((h true).mul (h false))).smul
    (r := 1/2) ⟨1/2,by norm_num,by norm_num⟩
  convert k using 1
  funext p
  have ht : direction 0 = basis false := by funext i; cases i <;> simp [direction,basis]
  rw [← seam_zero,cross_formula hx,ht,leg_left,leg_left]

theorem linked (hx : f.r x = x) (y : X) :
    Acts f poles (fun _ => bond x y + bond (f.r x) (f.r y)) := by
  simp only [bond,hx,add_add_add_comm (siteSpin 0 x true * siteSpin 0 y false)
    (siteSpin 0 x false * siteSpin 0 y true),← mul_add]
  exact ((fixed_act hx true).mul (total_act _ _ pole)).add
    ((fixed_act hx false).mul (total_act _ _ pole))

theorem ordinary (h : f.Allowed x y) :
    Acts f poles (fun _ => (1+bond x y)+(1+bond (f.r x) (f.r y))) := by
  have aux {u v : X} (hu : f.inside u) (hv : f.inside v) :
      Acts f poles (fun _ => bond u v + bond (f.r u) (f.r v)) := by
    simp only [bond,add_add_add_comm (siteSpin 0 u true * siteSpin 0 v false)
      (siteSpin 0 u false * siteSpin 0 v true)]
    exact (interior_act hu hv true).add (interior_act hu hv false)
  have ht := (Acts.unit (V := poles) (f := f)).add Acts.unit
  rw [add_add_add_comm]
  rcases f.either x with hx|hx|hx
  · rcases f.either y with hy|hy|hy
    · exact ht.add (aux hx hy)
    · rw [← h.1 hx hy,f.inv,bond_swap (f.r x),add_add_add_comm]
      exact (cross hx).add (cross hx)
    rw [bond_swap x,bond_swap (f.r x)]
    exact ht.add (linked hy _)
  · rcases f.either y with hy|hy|hy
    · rw [← h.2 hy hx,f.inv,bond_swap (f.r y),add_add_add_comm]
      exact (cross hy).add (cross hy)
    · have he := aux hx hy
      rw [f.inv,f.inv,add_comm] at he
      exact ht.add he
    rw [bond_swap x,bond_swap (f.r x)]
    exact ht.add (linked hy _)
  exact ht.add (linked hx _)

def term (e : Edge n p) (t : ℝ) :=
  1 + seam (rectTip e) e.1 (if seamX e then t else 0)

theorem paired_term (e : Edge n p) :
    Acts (axisFold n p) poles (fun t => term e t + term (flipEdge e) t) := by
  have h : (axisFold n p).Allowed (rectTip e) e.1 := (axis_valid n p).2 e
  rcases e with ⟨⟨x,y⟩,_|_⟩
  · by_cases hx : x.val+1 = side n
    · have hz : x = -1 := by
        rw [eq_neg_iff_add_eq_zero,← ZMod.natCast_zmod_val x,
          ← Nat.cast_one (R := Coord n),← Nat.cast_add,hx,ZMod.natCast_self]
      have hs : seamX (n := n) (p := p) ((x,y),false) = true := by simp [seamX,lastCoord,hx]
      have he : flipEdge ((x,y),false) = ((x,y),false) := by simp [flipEdge,hz,flipX]
      have hi : (axisFold n p).inside (0,y) := by simp [axisFold,side]
      have hg : term ((x,y),false) = (fun t => 1+seam (0,y) ((axisFold n p).r (0,y)) t) := by
        funext t
        rw [term,hs,ite_eq_left rfl]
        simp [hz,rectTip,axisFold,flipX]
      rw [he,hg]
      exact (seam_acts hi).add (seam_acts hi)
    have ht : (flipX (x+1)).val+1 ≠ side n := by
      have := x.val_lt
      have hh : 4 ≤ side n := by unfold side; omega
      rw [flip_val,plus_one_val]; split <;> omega
    have hh := ordinary h
    simp only [rectTip,Bool.false_eq_true,ite_false,axisFold] at hh
    simp only [term,seamX,lastCoord,flipEdge,rectTip,hx,ht,flip_step,decide_false,
      ite_false,Bool.false_eq_true,seam_zero,Bool.and_false]
    rw [bond_swap (flipX x,y)]
    exact hh
  simpa [term,seamX,flipEdge,rectTip,seam_zero,axisFold] using ordinary h

end Arcs
end Half
