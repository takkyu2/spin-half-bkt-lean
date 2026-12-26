module

public import Half.AnnulusBound
public import Half.FailedPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Unconditional induction on charge suppression with finitely many independent bits per block. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


theorem sparse_step (hc : cold ρ a) (hK : 2^n ≤ K) (he : ¬ early ρ n)
    (hs : ∀ k < n, Sparse hr K k) : Sparse hr K n := by
  intro m l _ _ dm dl hm hl
  have h := late_big hc he
  have hd : 4 ≤ demand n := by
    unfold demand
    linarith only [show (10:ℝ)^12 ≤ n by exact_mod_cast h]
  have hu : Large a (lag n) m l :=
    ⟨dm,dl,(late_anchor hc he).trans hm,(late_anchor hc he).trans hl⟩
  have ht := tally_price (K:=K) hr hc hu (fun k hk => hs k (hk.trans (lag_lt h)))
  have hi : Rare (prob hr m l (Label K)) (isolated n) (gapSize n) (shape ρ m l) (demand n) := isolated_rare h hm hl ht
  have hb : Rare (prob hr m l (Label K)) (blocked n) (gapSize n) (shape ρ m l) (demand n) := blocked_rare (m:=m) (l:=l) hr h hK
  have hj : Rare (prob hr m l (Label K)) (crowded n) (gapSize n) (shape ρ m l) (demand n) := crowded_rare h (hs (lag n) (lag_lt h)) dm dl hm hl
  have hv : Rare (prob hr m l (Label K)) (fun i z => blocked n i z ∨ crowded n i z)
      (gapSize n) (shape ρ m l) (demand n/4) := hb.or hj (by linarith) (d:=demand n/4) (by linarith)
  have hall : Rare (prob hr m l (Label K))
      (fun i z => (blocked n i z ∨ crowded n i z) ∨ isolated n i z)
      (gapSize n) (shape ρ m l) (rate ρ n) :=
    hv.or (d:=rate ρ n) (hi.relax (B:=isolated n) (by linarith) fun _ _ h => h)
    (by linarith) (by linarith only [late_rate h he])
  intro ι _ f hf
  refine hall.relax (B:=active n) le_rfl ?_ f hf
  intro i z hz
  by_cases h' : blocked n i z ∨ crowded n i z
  · exact Or.inl h'
  exact Or.inr ⟨hz,(not_or.mp h').1,(not_or.mp h').2⟩

theorem sparse (hr : Ready ρ a) (hc : cold ρ a) (hK : 2^n ≤ K) : Sparse hr K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : early ρ n
    · exact start hr K hc he
    exact sparse_step hc hK he fun k hk =>
      ih k hk ((Nat.pow_le_pow_right (by decide) hk.le).trans hK)


end Vortex

end Sheet
end Half
