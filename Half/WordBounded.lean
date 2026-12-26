module

public import Half.Obstructed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Simultaneous avoidance at separated centres, without independence of different scales. -/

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


def noHit (n : ℕ) (f : ι → Sites m l) (g : ι → ↥(disc (2^n))) (z : Photo a K m l) :=
  ∀ i, ∀ t : Fin K, t.val < 2^(n/2) → Dark (keys m l (lift (f i)) (g i) t)
    (target (lift (f i)) (g i)) z

theorem avoidance (hr : Ready ρ a) (hK : 2^n ≤ K) (hf : Spread (gapSize n) f)
    (g : ι → ↥(disc (2^n))) :
    (prob hr m l (Label K)).chance (noHit n f g) ≤
      Real.exp (-1/256*(Fintype.card ι*(2:ℝ)^(n/2))) := by
  have ht : 2^(n/2) ≤ K := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hK
  let s (j : ι × Fin (2^(n/2))) :=
    keys m l (lift (f j.1)) (g j.1) (Fin.castLE ht j.2)
  let u (j : ι × Fin (2^(n/2))) : Key m l K → Bool :=
    target (lift (f j.1)) (g j.1)
  have he : (2^n+1)+(2^n+1) ≤ gapSize n := by
    have := gap_room n
    have hp : 0 < (2:ℕ)^n := by positivity
    omega
  have hd (i j : ι × Fin (2^(n/2))) (h : i ≠ j) : Disjoint (s i) (s j) := by
    exact key_disjoint (in_disc.mp (g i.1).prop) (in_disc.mp (g j.1).prop)
      he (fun hu hv => h (Prod.ext (hf _ _ hu) (Fin.ext (congrArg (fun q : Fin K => q.val) hv))))
  have hh := dark_chance hr s u (fun _ => key_count ..) hd
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact le_trans (Mass.chance_le _ (A:=noHit n f g)
    (B:=fun z => ∀ j, Dark (s j) (u j) z) (fun z hz j => hz _ _ j.2.isLt)) hh

omit [NeZero m] [NeZero l] [Fintype ι] in
theorem block_choice (z : Photo a K m l) (h : ∀ i, blocked n (f i) z) :
    ∃ g, noHit n f g z := by
  unfold blocked at h
  choose g hg hh using h
  exact ⟨fun i => ⟨g i,hg i⟩,hh⟩


end Vortex

end Sheet
end Half
