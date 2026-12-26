module

public import Half.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A reflected trial swaps the two endpoints since the vorticity changes sign. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


structure Reflected (b : Bool) (a : P) (L M : Lights) (q p : Field) : Prop where
  light : ∀ i x, L i x = M i (around b a x)
  charge : ∀ x, q x = -p (onFace b a x)

def rebound (b : Bool) : Equiv.Perm Dir :=
  ⟨bounce b,bounce b,fun d => bounce_twice d b,fun d => bounce_twice d b⟩

namespace Reflected

variable (u : Reflected b a L M q p)

include u

theorem offer (h : Move) (x : P) (d : Dir) :
    offers L h x d ↔ offers M h (onFace b a x) (bounce b d) := by
  unfold offers
  conv_rhs => rw [← (rebound b).forall_congr_right]
  simp only [rebound,Equiv.coe_fn_mk,u.light,bounce_corner]
  have he (f : Dir) : bounce b f = bounce b d ↔ f = d := (rebound b).injective.eq_iff
  simp only [he]

theorem mutual_iff (h : Move) (x : P) (d : Dir) :
    accepts L h x d ↔ accepts M h (onFace b a x) (bounce b d) := by
  rw [accepts,accepts,u.offer,u.offer,mirrored,h.mirror,bounce_opp,opp_bounce]

theorem pin_eq (h : Move) (x : P) (d : Dir) :
    pin L q h x d = pin M p h (onFace b a (x+h.toP d)) (other b d) := by
  have hu := u.mutual_iff h x d
  rw [← opp_bounce,mirrored,h.mirror]
  by_cases hh : accepts L h x d
  · simp only [pin,hh,(hu.mp hh).back,ite_true,u.charge,mirrored,h.mirror,
      neg_neg,Move.opposite,add_neg_cancel_right]
    exact min_comm _ _
  rw [(pin_null hh).1, (pin_null (mt hu.mpr hh)).2]

theorem advance_eq (h : Move) : Reflected b a L M (advance L q h) (advance M p h) := by
  refine ⟨u.light,fun x => ?_⟩
  have he :
      ∑ d, (pin L q h x d - pin L q h (x+h.toP d) (opp d)) =
      -∑ d, (pin M p h (onFace b a x) d - pin M p h (onFace b a x+h.toP d) (opp d)) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (rebound b) _ _ fun d => ?_
    change _ = -(pin _ _ _ _ (bounce b d) - pin _ _ _ _ (opp (bounce b d)))
    rw [u.pin_eq,u.pin_eq,Move.opposite,add_neg_cancel_right,mirrored,h.mirror,← opp_bounce,
      ← opp_bounce,bounce_opp,← opp_bounce,opp_opp,neg_sub]
    rfl
  rw [advance,advance,he,u.charge]
  abel

end Reflected


end Vortex

end Sheet
end Half
