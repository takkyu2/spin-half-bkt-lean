module

public import Half.Trials
public import Half.MoveRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Only the deterministic range grows with the number of trials, not their support bound. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


variable {H : List Move}

theorem deposit_null (L : Lights) (hh : Fits r H)
    (hu : ∀ y, Near (2*r) y x → q y = 0) (b : Bool) : deposit L q H b x = 0 := by
  induction H generalizing q with
  | nil => rfl
  | cons h H ih =>
    rw [deposit,Pi.add_apply,Pi.add_apply,erase_null _ hh.head hu,zero_add]
    exact ih hh.tail fun y hy => by
      have ht := survives L q h y
      rw [hu y hy] at ht
      omega

theorem Coincide.finish (hh : Fits r H) (u : Coincide s x L M q p)
    (hs : H.length*(3*r+1) ≤ s) :
    run L q H x = run M p H x ∧ ∀ b, deposit L q H b x = deposit M p H b x := by
  induction H generalizing q p s with
  | nil => exact ⟨u.same,fun _ => rfl⟩
  | cons h H ih =>
    rw [List.length_cons,add_mul,one_mul] at hs
    have ht : Coincide (H.length*(3*r+1)) x L M (advance L q h) (advance M p h) := by
      intro y hy
      exact ⟨(u.shrink hy (by omega : (2*r+1)+_ ≤ s)).advance_eq hh.head,
        (u _ (hy.upper (by omega))).2⟩
    have he := ih hh.tail ht le_rfl
    refine ⟨he.1,fun b => ?_⟩
    have hm := u.shrink (.self x 0) (by omega : 3*r+1+0 ≤ s)
    simp only [deposit,Pi.add_apply,hm.erase_eq hh.head,he.2]

theorem Coincide.run (hh : Fits r H) (u : Coincide s x L M q p)
    (hs : H.length*(3*r+1) ≤ s) : run L q H x = run M p H x := (finish hh u hs).1

theorem Coincide.deposit (hh : Fits r H) (u : Coincide s x L M q p)
    (hs : H.length*(3*r+1) ≤ s) : ∀ b, deposit L q H b x = deposit M p H b x :=
  (finish hh u hs).2


end Vortex

end Sheet
end Half
