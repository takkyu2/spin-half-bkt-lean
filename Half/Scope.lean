module

public import Half.Residue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A layer depends only on the stated neighbourhood, independently of the torus and outer boundary. -/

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


def reach (n : ℕ) := 32*(2^n)^4+2

def Same (S T : Scene) (s : ℕ) (x : P) :=
  ∀ y, Near s y x → S.node y = T.node y ∧ ∀ i, S.light i y = T.light i y

theorem Same.restrict (h : Same S T s x) (he : r ≤ s) : Same S T r x :=
  fun y u => h y (u.upper he)

theorem Same.program_eq (h : Same S T (reach n) x) :
    S.residue n x = T.residue n x ∧ ∀ b, S.sheet n b x = T.sheet n b x := by
  refine Coincide.finish (program_fits n) ?_ (scope n)
  intro y hy
  refine ⟨S.initial_eq (fun z hz => (h _ (hz.join hy ?_)).1),(h y (hy.upper ?_)).2⟩ <;>
    unfold reach <;> omega

theorem layer_step (S : Scene) (k : ℕ) (b : Bool) (x : P) :
    S.layer k b x = S.sheet (k+1) b x - S.sheet k b x := by
  rw [sheet_sum,sheet_sum,sum_range_succ,add_sub_cancel_left]

theorem reach_mono (he : k ≤ n) : reach k ≤ reach n := by unfold reach; gcongr

theorem Same.layer_eq (h : Same S T (reach (k+1)) x) (b : Bool) :
    S.layer k b x = T.layer k b x := by
  rw [layer_step,layer_step,h.program_eq.2,(h.restrict (reach_mono (Nat.le_succ _))).program_eq.2]

theorem Same.residue_eq (h : Same S T (reach k) x) : S.residue k x = T.residue k x :=
  h.program_eq.1

theorem layer_active (h : S.layer k b x ≠ 0) :
    ∃ y, Near (2*2^(k+1)) y x ∧ S.residue k y ≠ 0 := by
  by_contra! hh
  exact h (empty_layer hh b)

theorem step_future (S : Scene) (he : k ≤ n) :
    ∃ H, Fits (2^n) H ∧ S.residue n = run S.light (S.residue k) H ∧
      S.sheet n = S.sheet k + deposit S.light (S.residue k) H := by
  obtain ⟨H,hH⟩ := program_prefix he
  refine ⟨H,fun h hh => program_fits n h (hH.symm ▸ List.mem_append_right _ hh),?_,?_⟩
  · rw [residue,hH,run_append]; rfl
  rw [sheet,hH,deposit_append]; rfl

theorem fixed_if_empty (S : Scene) (he : k ≤ n)
    (hu : ∀ y, Near (2*2^n) y x → S.residue k y = 0) (b : Bool) :
    S.sheet n b x = S.sheet k b x := by
  obtain ⟨H,hH,_,ht⟩ := S.step_future he
  rw [ht,Pi.add_apply,Pi.add_apply,deposit_null _ hH hu,add_zero]


end Scene

end Vortex

end Sheet
end Half
