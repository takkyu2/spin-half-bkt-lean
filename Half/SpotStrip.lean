module

public import Half.Balance
public import Half.SpotZone
public import Half.Aspect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shape comparison of two-edge characteristic functions on arbitrary periods. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Mix

namespace Spot

variable {q r : Spot} {l m d a s u : ℕ}


theorem strip (hc : 0 ≤ c) (h : near d a q) (h' : near d a r) (h₀ : a < d)
    (hs : side s = 4*d) (hp : side s ≤ side p) (hm : side s ≤ side n)
    (hn : side n ≤ 4*side s) (hv : side p ≤ 4*side s) :
    (sense q r n p c - sense q r s p c)^2 ≤
      areaCost c ^ 7 * (fee c a * (d:ℝ) ^ (-exponent 0 1 c)) := by
  let u := 2*(side n - 2*d)-4
  have hu : side u = 2*(side n - 2*d) := by unfold u side at *; omega
  have hq := h.fit h₀
  have hr := h'.fit h₀
  have h₁ := center_mean hc (show side n = 2*d + (side n - 2*d) by omega)
    (by omega : q.x < 2*d) (by omega : r.x < 2*d) p (sense q r s p c)
  have h₂ := fluct hc (show side s = 2*(2*d) by omega) hq hr p
  have h₃ := clear_hs hc hu p
  have hx := le_of_tendsto_of_tendsto' (h₁.pow 2) (h₂.mul h₃) (fun k =>
    (sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))).trans (trace_cs _ _))
  have hd : delta q r s p (2*d) c ≤ fee c a * (d:ℝ) ^ (-exponent 0 1 c) :=
    (le_abs_self _).trans (separated hc h h' h₀ hs hp)
  have he := strip_ratio hc hv (show Even (side s) by rw [hs]; exact ⟨2*d,by omega⟩)
    hm hn (show side s + side u = 2*side n by omega)
  have hz := mul_le_mul hd he (mul_nonneg (freeZ_pos ..).le (freeZ_pos ..).le)
    (by unfold fee; have := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) d) (-exponent 0 1 c); positivity)
  apply le_of_mul_le_mul_right _ (pow_pos (freeZ_pos 0 c n p) 2)
  linarith only [hx,hz]

def slide (d : ℕ) (q : Spot) : Spot := ⟨d+q.x,d+q.y,q.i,q.t⟩
def turn (q : Spot) : Spot := ⟨q.y,q.x,!q.i,q.t⟩

theorem slide_eq (q r : Spot) (n p : ℕ) (c : ℝ) (d : ℕ) :
    sense (slide d q) (slide d r) n p c = sense q r n p c := by
  let f : Equiv.Perm (Rect n p) := Equiv.addLeft ((d,d) : Rect n p)
  let e := f.prodCongr (Equiv.refl Bool)
  have h (s : Spot) : (slide d s).edge n p = e (s.edge n p) := by
    simp [edge,slide,e,f]
  symm
  unfold sense ch
  congr 1
  apply netZ_rename 0 c f e
  · rintro ⟨⟨x,y⟩,i⟩ b
    cases b <;> cases i <;> simp [f,e,gridNet,rectTip,add_assoc]
  intro j b
  simp only [tag,Pi.add_apply,test,h,e.injective.eq_iff]
  rfl

theorem turn_eq (q r : Spot) (n p : ℕ) (c : ℝ) :
    sense q.turn r.turn p n c = sense q r n p c := by
  let e := swapEdge n p
  have h (s : Spot) : s.turn.edge p n = e (s.edge n p) := rfl
  symm
  unfold sense ch
  rw [← freeZ_eq,← freeZ_eq,freeZ_swap]
  congr 1
  apply netZ_rename 0 c (Equiv.prodComm _ _) e
  · rintro ⟨⟨x,y⟩,i⟩ b
    cases b <;> cases i <;> rfl
  intro j b
  simp only [tag,Pi.add_apply,test,h,e.injective.eq_iff]
  rfl

end Spot


end Clock
end Half
