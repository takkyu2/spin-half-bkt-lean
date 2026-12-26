module

public import Half.Choices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Many separated survivors before the later stages are exponentially unlikely by induction. -/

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


def crowded (n : ℕ) (i : Sites m l) (z : Photo a K m l) :=
  ∃ g : Fin Count → Sites m l, Spread (gapSize (lag n)) g ∧
    ∀ j, Within (10*2^n) (g j) i ∧ active (lag n) (g j) z

def neighbourhood (i : Sites m l) (g : Picks n) : Fin Count → Sites m l :=
  fun j => i + project m l (g j)

def packed (f : ι → Sites m l) (g : ι → Picks n) (z : Photo a K m l) :=
  ∀ i, Spread (gapSize (lag n)) (neighbourhood (f i) (g i)) ∧
    ∀ j, active (lag n) (neighbourhood (f i) (g i) j) z

omit [NeZero m] [NeZero l] in
theorem choose_pack (z : Photo a K m l) (h : crowded n i z) :
    ∃ g : Picks n, Spread (gapSize (lag n)) (neighbourhood i g) ∧
      ∀ j, active (lag n) (neighbourhood i g j) z := by
  obtain ⟨f,hf,he⟩ := h
  choose x hx hs using fun j => (he j).1
  let g : Picks n := fun j => ⟨x j,in_disc.mpr (hx j)⟩
  have hu : neighbourhood i g = f := funext fun j => (hs j).symm
  exact ⟨g,hu.symm ▸ hf,by rw [hu]; exact fun j => (he j).2⟩

omit [NeZero m] [NeZero l] [Fintype ι] in
theorem spread_pairs (h : Big n) (hf : Spread (gapSize n) f) {g : ι → Picks n}
    (hg : ∀ i, Spread (gapSize (lag n)) (neighbourhood (f i) (g i))) :
    Spread (gapSize (lag n)) (fun p : ι × Fin Count => neighbourhood (f p.1) (g p.1) p.2) := by
  have he (i j) : Within (10*2^n) (neighbourhood (f i) (g i) j) (f i) :=
    ⟨g i j,in_disc.mp (g i j).prop,rfl⟩
  rintro ⟨i,j⟩ ⟨u,v⟩ hx
  have hu := hf i u (((he i j).symm.plus hx).join (he u v) (gap_separation h))
  subst u
  exact Prod.ext rfl (hg i j v hx)

theorem crowded_rare (h : Big n) (hs : Sparse hr K (lag n))
    (dm : Dyad m) (dl : Dyad l) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l) :
    Rare (prob hr m l (Label K)) (crowded n) (gapSize n) (shape ρ m l) (demand n) := by
  intro ι _ f hf
  have he : gapSize (lag n) ≤ gapSize n := by have := gap_separation h; omega
  refine select _ (picks_exp h) _ (packed f) ?_ ?_ (late_slope h hr.nn)
  · intro z hz
    choose g hg using fun i => choose_pack z (hz i)
    exact ⟨g,hg⟩
  intro g
  by_cases hh : ∃ z : Photo a K m l, packed f g z
  · obtain ⟨z,hz⟩ := hh
    have ht := hs dm dl (he.trans hm) (he.trans hl) _ (spread_pairs (g:=g) h hf (fun i => (hz i).1))
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,show (Count:ℝ) = 10^7 by norm_num [Count],
      mul_comm (Fintype.card ι:ℝ),← mul_assoc,mul_comm (rate ρ _)] at ht
    apply le_trans _ ht
    exact Mass.chance_le _ (fun z hz i => (hz i.1).2 i.2)
  have hz : ∀ z : Photo a K m l, ¬packed f g z := not_exists.mp hh
  simp [Mass.chance,Mass.avg,Mass.bit,hz,(Real.exp_pos _).le]


end Vortex

end Sheet
end Half
