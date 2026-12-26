module

public import Half.Avoid
public import Half.Photo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Independent finite marks are used only through their exact flip symmetry. -/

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


abbrev Key (m l K : ℕ) := Sites m l × Fin K

def coin (z : Photo a K m l) (q : Key m l K) := (z q.1.1 q.1.2).2.2 q.2

def flipAll (u : Key m l K → Bool) (z : Photo a K m l) : Photo a K m l :=
  fun x y => ((z x y).1, (z x y).2.1, fun i => (z x y).2.2 i ^^ u ((x,y),i))

omit [NeZero m] [NeZero l] in
theorem flip_twice (u : Key m l K → Bool) (z : Photo a K m l) : flipAll u (flipAll u z) = z := by
  funext x y; simp [flipAll]

def modify (a : ℕ) [NeZero a] (s : Finset (Key m l K)) (f : ↥s → Bool) :
    Equiv.Perm (Photo a K m l) :=
  let u := fun q => if h : q ∈ s then f ⟨q,h⟩ else false
  ⟨flipAll u,flipAll u,flip_twice u,flip_twice u⟩

def fill (z : Photo a K m l) (s : Finset (Key m l K)) (u : Key m l K → Bool) (q : ↥s) :=
  coin z q.val ^^ u q.val

variable (z : Photo a K m l) {q : Key m l K}

omit [NeZero m] [NeZero l] in
theorem modify_eq (s : Finset (Key m l K)) (f : ↥s → Bool) (q : Key m l K) :
    coin (modify a s f z) q = (coin z q ^^ (if h : q ∈ s then f ⟨q,h⟩ else false)) := rfl

omit [NeZero m] [NeZero l] in
theorem fill_inside {s : Finset (Key m l K)} (u : Key m l K → Bool) (h : q ∈ s) :
    coin (modify a s (fill z s u) z) q = u q := by
  rw [modify_eq,dite_eq_left h]
  simp [fill]

omit [NeZero m] [NeZero l] in
theorem fix_else {s : Finset (Key m l K)} (f : ↥s → Bool) (h : q ∉ s) :
    coin (modify a s f z) q = coin z q := by rw [modify_eq,dite_eq_right h]; simp

def Dark (s : Finset (Key m l K)) (u : Key m l K → Bool) (z : Photo a K m l) :=
  ¬ ∀ q ∈ s, coin z q = u q

theorem dark_chance (hr : Ready ρ a) {ι : Type} [Fintype ι]
    (s : ι → Finset (Key m l K)) (u : ι → Key m l K → Bool)
    (h : ∀ i, (s i).card ≤ 8)
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j)) :
    (prob hr m l (Label K)).chance (fun z => ∀ i, Dark (s i) (u i) z) ≤
      Real.exp (-1/256*Fintype.card ι) := by
  refine Mass.avoid _ (fun i => Dark (s i) (u i)) (fun i => ↥(s i) → Bool)
    (fun i => modify a (s i)) ?_ (fun i f z => rfl) ?_
  · intro i
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (h i))
  intro i z
  refine ⟨fill z (s i) (u i),fun hu => hu (fun q hq => fill_inside z _ hq),?_⟩
  intro j hj hh he
  exact hh fun q hq => (fix_else z _ (disjoint_left.mp (hd j i hj) hq)).symm.trans (he _ hq)


end Vortex

end Sheet
end Half
