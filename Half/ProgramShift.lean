module

public import Half.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Translations follow by two mirrors, even on a field with nonzero winding. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


structure Shifted (a : P) (L M : Lights) (q p : Field) : Prop where
  light : ∀ i x, L i x = M i (x+a)
  charge : ∀ x, q x = p (x+a)

theorem Shifted.pair (u : Shifted a L M q p) :
    ∃ N v, Reflected false (0,0) L N q v ∧ Reflected false a N M v p := by
  refine ⟨fun i x => M i (around false a x),fun x => -p (onFace false a x),?_,
    ⟨fun _ _ => rfl,fun _ => rfl⟩⟩
  constructor
  · intro i x; rw [u.light]; congr 1
    simp [around,mir,add_comm]
  intro x; rw [u.charge,neg_neg]; congr 1
  simp [onFace,around,mir,e,axis,Prod.ext_iff]; omega

theorem Shifted.roll (u : Shifted a L M q p) (H : List Move) :
    Shifted a L M (run L q H) (run M p H) := by
  refine ⟨u.light,fun x => ?_⟩
  obtain ⟨N,v,h,k⟩ := u.pair
  rw [(h.roll H).charge,(k.roll H).charge,neg_neg]
  congr 1
  simp [onFace,around,mir,e,axis,Prod.ext_iff]; omega

theorem Shifted.deposit_eq (u : Shifted a L M q p) (H : List Move) (c : Bool) (x : P) :
    deposit L q H c x = deposit M p H c (x+a) := by
  obtain ⟨N,v,h,k⟩ := u.pair
  have he : onEdge false c a (onEdge false c (0,0) x) = x+a := by
    cases c <;> simp [onEdge,around,mir,e,axis,Prod.ext_iff] <;> omega
  rw [h.deposit_eq,k.deposit_eq,he]
  cases c <;> simp [modSign]


end Vortex

end Sheet
end Half
