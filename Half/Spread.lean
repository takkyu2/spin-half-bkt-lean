module

public import Half.PhotoCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Joint rarity of arbitrary separated families. The aspect cost occurs once per torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Fintype Ω]
  {C D ρ : ℝ} {p : Mass Ω} {f : ι → Sites m l} {A : Sites m l → Ω → Prop}

set_option synthInstance.maxSize 512


def Spread (r : ℕ) (f : ι → Sites m l) := ∀ i j, Within r (f i) (f j) → i = j

omit [Fintype ι] in
theorem Spread.restrict (u : Spread r f) (h : s ≤ r) : Spread s f :=
  fun i j e => u i j (e.upper h)

omit [Fintype ι] [Fintype κ] in
theorem Spread.comp {g : κ → ι} (u : Spread r f) (h : Function.Injective g) :
    Spread r (f ∘ g) := fun i j e => h (u (g i) (g j) e)

omit [Fintype ι] in
theorem Spread.injective (u : Spread r f) : Function.Injective f := by
  intro i j h
  exact u i j (by rw [h]; exact .self ..)

omit [Fintype ι] in
theorem Spread.swap (u : Spread r f) : Spread r (fun i => (f i).swap) :=
  fun i j e => u i j e.swap

omit [Fintype ι] in
theorem Spread.shift (u : Spread r f) (x : Sites m l) : Spread r (fun i => f i+x) := by
  intro i j h
  exact u i j (by simpa using h.shift (-x))

omit [Fintype ι] in
theorem Spread.close (u : Spread r f) {g : ι → Sites m l}
    (h : ∀ i, Within t (g i) (f i)) (he : t+s+t ≤ r) : Spread s g :=
  fun i j hu => u i j (((h i).symm.plus hu).join (h j) he)

omit [Fintype ι] in
theorem Spread.unique (u : Spread r f) {x : Sites m l} {i j : ι}
    (h : Within t x (f i)) (h' : Within s x (f j)) (he : t+s ≤ r) : i = j :=
  u i j (h.symm.join h' he)

def Rare (p : Mass Ω) (A : Sites m l → Ω → Prop) (r : ℕ) (C D : ℝ) :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Sites m l), Spread r f →
    p.chance (fun z => ∀ i, A (f i) z) ≤ Real.exp (C-D*Fintype.card ι)

omit [Fintype ι] in
theorem Rare.subset (u : Rare p A r C D) (f : ι → Sites m l) (h : Spread r f)
    (s : Finset ι) : p.chance (fun z => ∀ i ∈ s, A (f i) z) ≤ Real.exp (C-D*s.card) := by
  have hh := u (f ∘ (Subtype.val : (↥s) → ι)) (h.comp Subtype.val_injective)
  rw [Fintype.card_coe] at hh
  exact le_trans (p.chance_le (B:=fun z => ∀ i : ↥s, A (f i) z) fun _ hz i => hz i i.prop) hh

theorem Rare.sum (u : Rare p A r C D) (f : ι → Sites m l) (h : Spread r f) :
    p.Cost (fun z => ∑ i, Mass.bit (A (f i) z))
      (C+Fintype.card ι * Real.exp (1-D)) := by
  have he := Mass.rare p (fun i => A (f i)) univ (fun _ => 1) (d:=D) (C:=C)
    (fun s _ => u.subset f h s)
  simpa [nsmul_eq_mul] using he


end Vortex

end Sheet
end Half
