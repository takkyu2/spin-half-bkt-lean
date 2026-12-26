module

public import Half.Scene
public import Half.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Scale-by-scale residual charge and the integer sheet added to the original angles. -/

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


def residue (S : Scene) (n : ℕ) := run S.light S.initial (program n)

def layer (S : Scene) (k : ℕ) :=
  deposit S.light (S.residue k) (batch (2^(k+1)))

def sheet (S : Scene) (n : ℕ) := deposit S.light S.initial (program n)

def corrected (S : Scene) (n : ℕ) (b : Bool) (x : P) :=
  S.link b x - 4*(S.sheet n b x:ℝ)

theorem initial_zero (S : Scene) : S.residue 0 = S.initial := rfl

theorem next (S : Scene) (n : ℕ) :
    S.residue (n+1) = run S.light (S.residue n) (batch (2^(n+1))) := by
  rw [residue,program,run_append]; rfl

theorem remains (S : Scene) (he : k ≤ n) : Remains (S.residue n) (S.residue k) := by
  obtain ⟨H,h⟩ := program_prefix he
  rw [residue,h,run_append]
  exact remaining _ _ _

theorem abs_residue (S : Scene) (n : ℕ) (x : P) : |S.residue n x| ≤ 2 :=
  ((S.remains (Nat.zero_le n)).abs x).trans (S.bounded x)

theorem empty_layer (hu : ∀ y, Near (2*2^(k+1)) y x → S.residue k y = 0) (b : Bool) :
    S.layer k b x = 0 := deposit_null _ (batch_fits _) hu b

theorem layer_bound (S : Scene) (k : ℕ) (b : Bool) (x : P) :
    |S.layer k b x| ≤ 32*(2^(k+1):ℤ)^4 := by
  let m := 2^(k+1)
  have ht : (↑(batch m).length:ℤ) ≤ 4*(m:ℤ)^3 :=
    by exact_mod_cast batch_length (show 1 ≤ m by unfold m; exact one_le_pow₀ (by omega))
  refine le_trans (deposit_bound _ (batch_fits m) (S.abs_residue k) b x)
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  unfold m
  push_cast
  exact le_of_eq (by ring)

theorem sheet_sum (S : Scene) (n : ℕ) (b : Bool) (x : P) :
    S.sheet n b x = ∑ k ∈ range n, S.layer k b x := by
  induction n with
  | zero => simp [sheet,program,deposit]
  | succ n ih =>
    rw [sum_range_succ,← ih,sheet,program,deposit_append]
    rfl

theorem curl_corrected (S : Scene) (n : ℕ) (x : P) :
    curl (S.corrected n) x = 4 * S.residue n x := by
  have hh : curl (S.sheet n) x = S.initial x - S.residue n x := curl_deposit ..
  have ht := congrArg (fun i : ℤ => (i:ℝ)) hh
  have hu := S.quantized x
  simp only [curl] at ht hu
  push_cast at ht
  simp only [curl,corrected]
  linarith


end Scene

end Vortex

end Sheet
end Half
