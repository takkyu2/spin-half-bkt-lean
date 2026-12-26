module

public import Half.Scene
public import Half.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Mirror covariance on the universal cover. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase

variable {x y z a : P} {b c : Bool} {n j k r s : ℕ}

namespace Scene

variable {S T : Scene}


structure Mirror (b : Bool) (a : P) (S T : Scene) : Prop where
  positions : ∀ x, S.node x = Phase.reflect b (T.node (around b a x))
  light : ∀ i x, S.light i x = T.light i (around b a x)

theorem Mirror.along (u : Mirror b a S T) (x : P) :
    S.link b x = -T.link b (onFace b a x) := by
  have he : around b a (x+e b) = onFace b a x := by
    rw [across,onFace,sub_eq_add_neg]
    cases b <;> rfl
  rw [link,u.positions,u.positions,he,link,onFace,sub_add_cancel]
  exact jump_reflect _ _ _

theorem Mirror.across (u : Mirror b a S T) (x : P) :
    S.link (!b) x = T.link (!b) (around b a x) := by
  have he : around b a (x+e (!b)) = around b a x+e (!b) := by
    rw [Vortex.across]
    cases b <;> rfl
  rw [link,u.positions,u.positions,he,link]
  have ht := jump_perp (!b) (T.node (around b a x)) (T.node (around b a x+e (!b)))
  rwa [Bool.not_not] at ht

theorem Mirror.charge (u : Mirror b a S T) :
    Reflected b a S.light T.light S.initial T.initial := by
  refine ⟨u.light,fun x => ?_⟩
  have hr : curl S.link x = -curl T.link (onFace b a x) := by
    have ha := u.along
    have hb := u.across
    have he (c : Bool) : mir c (e c) = -e c := by cases c <;> rfl
    have hf (c : Bool) : mir c (e (!c)) = e (!c) := by cases c <;> rfl
    have hh (c : Bool) : onFace c a (x+e (!c)) = onFace c a x + e (!c) := by rw [mirrored,hf]
    have hm (c : Bool) : around c a (x+e c) = onFace c a x := by
      rw [Vortex.across,he,onFace,sub_eq_add_neg]
    have hn (c : Bool) : onFace c a x + e c = around c a x := sub_add_cancel ..
    have ht := hh b
    cases b <;> simp only [Bool.not_true,Bool.not_false] at hb ht <;>
      simp only [curl,ha,hb,hm,ht,hn] <;> ring
  rw [S.quantized,T.quantized] at hr
  exact_mod_cast (show (S.initial x:ℝ) = -(T.initial (onFace b a x):ℝ) by linarith)

structure Shift (a : P) (S T : Scene) : Prop where
  links : ∀ b x, S.link b x = T.link b (x+a)
  light : ∀ i x, S.light i x = T.light i (x+a)

theorem Shift.of_nodes (u : ∀ x, S.node x = T.node (x+a))
    (v : ∀ i x, S.light i x = T.light i (x+a)) : Shift a S T := by
  exact ⟨fun b x => by rw [link,u,u,add_right_comm,link],v⟩

theorem Shift.charge (u : Shift a S T) : Shifted a S.light T.light S.initial T.initial := by
  exact ⟨u.light,fun x => by simp only [initial,curl,u.links,add_right_comm x (e _) a]⟩


end Scene

end Vortex

end Sheet
end Half
