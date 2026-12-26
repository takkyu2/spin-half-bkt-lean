module

public import Half.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Turning a separated simultaneous bound into an exponential moment for the full count. -/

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


open Modes (cell read_digits lowDigit digits G tiled tiling_sum)

variable {v w : ℕ} [NeZero m] [NeZero l] [NeZero v] [NeZero w] [NeZero t]

theorem read_within (h : m = t*v) (hr : r < t) {x y : ZMod v} (u : ZMod t)
    {z : ℤ} (hz : |z| ≤ r) (he : digits h (x,u) = digits h (y,u) + z) : x = y := by
  have ht := congrArg (lowDigit h) he
  rw [read_digits,map_add,read_digits,map_intCast] at ht
  have hu : (z:ZMod t) = 0 := by simpa using ht.symm
  have hv := near_int (x:=z) (y:=0) (by rwa [sub_zero]) hr (by simpa using hu)
  rw [hv,Int.cast_zero,add_zero] at he
  exact (Prod.mk.inj ((digits h).injective he)).1

theorem color_spread (h : m = t*v) (g : l = t*w) (hr : r < t) (u : G t) :
    Spread r (fun i => cell h g i u) := by
  intro x y he
  obtain ⟨z,hz,hh⟩ := he
  simp only [Near,Prod.fst_zero,Prod.snd_zero,sub_zero] at hz
  exact Prod.ext (read_within h hr _ hz.1 (congrArg Prod.fst hh))
    (read_within g hr _ hz.2 (congrArg Prod.snd hh))

def number (A : Sites m l → Ω → Prop) (z : Ω) := ∑ i, Mass.bit (A i z)

theorem Rare.colors (u : Rare p A r C D) (h : m = t*v) (g : l = t*w) (hr : r < t) :
    p.Cost (fun z => number A z / (t:ℝ)^2) (C+↑m*l*Real.exp (1-D)) := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr (NeZero.pos t)
  let cost := C+↑m*l*Real.exp (1-D)
  have hn (c : ℝ) : (∑ _ : G t, ((t:ℝ)^2)⁻¹ * c) = c := by
    rw [sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,Nat.cast_mul,← sq,mul_inv_cancel_left₀
      (by positivity)]
  refine Mass.holder p (fun _ : G t => ((t:ℝ)^2)⁻¹) (fun _ => by positivity)
    (by simpa using (hn 1).le)
    (fun a z => ∑ i, Mass.bit (A (cell h g i a) z)) (fun _ => cost)
    (fun a => (u.sum _ (color_spread h g hr a)).weaken ?_) ?_ (hn cost).le
  · unfold cost
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
    have hv : v ≤ m := by rw [h]; exact Nat.le_mul_of_pos_left _ (NeZero.pos t)
    have hw : w ≤ l := by rw [g]; exact Nat.le_mul_of_pos_left _ (NeZero.pos t)
    gcongr
  intro z
  rw [number,tiling_sum h g,sum_comm,← mul_sum,div_eq_inv_mul]

theorem Rare.whole (u : Rare p A r C D) (ht : Dyad t) (hm : Dyad m) (hl : Dyad l)
    (hm' : t ≤ m) (hl' : t ≤ l) (hr : r < t) :
    p.Cost (fun z => number A z / (t:ℝ)^2) (C+↑m*l*Real.exp (1-D)) := by
  obtain ⟨i,h⟩ := ht.part hm hm'
  obtain ⟨j,g⟩ := ht.part hl hl'
  exact u.colors h g hr


end Vortex

end Sheet
end Half
