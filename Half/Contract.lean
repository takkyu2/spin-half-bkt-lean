module

public import Half.Jet
public import Half.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elimination of an internal line by contraction of a positive polynomial. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


variable {V : Set (Ω → Vec)} {f : Ω × Vec → ℂ}

def expansion (V : Set (Ω → Vec)) (f : Ω × Vec → ℂ) :=
  ∃ (a : Ω → ℂ) (b c : Ω → Vec), Good V a ∧ Ray V b ∧
    Good V (fun p => c p false + c p true) ∧
    ∀ p i, Jet (fun t => f (p,t • basis i)) (a p) (b p i) (c p i)

theorem expand {W : Set (Ω × Vec → Vec)} (h : Good W f) (he : W = more V) :
    expansion V f := by
  induction h with
  | num h =>
    refine ⟨_,_,fun _ _ => 0,.num h,.zero,(Good.zero V).add (Good.zero V),?_⟩
    intro p i
    simpa using Jet.plain _ 0 0
  | pair hu hv =>
    rw [he] at hu hv
    rcases hu with rfl|⟨u,hu,rfl⟩ <;> rcases hv with rfl|⟨v,hv,rfl⟩
    · refine ⟨_,_,fun _ _ => 1,.zero V,.zero,(Good.one V).add (Good.one V),?_⟩
      intro p i
      cases i <;> simpa [dot,basis,sq] using Jet.plain 0 0 1
    · refine ⟨_,_,fun _ _ => 0,.zero V,.atom hv,(Good.zero V).add (Good.zero V),?_⟩
      intro p i
      cases i <;> simpa [dot,basis] using Jet.plain 0 (v p _) 0
    · refine ⟨_,_,fun _ _ => 0,.zero V,.atom hu,(Good.zero V).add (Good.zero V),?_⟩
      intro p i
      cases i <;> simpa [dot,basis,mul_comm] using Jet.plain 0 (u p _) 0
    refine ⟨_,_,fun _ _ => 0,.pair hu hv,.zero,(Good.zero V).add (Good.zero V),?_⟩
    intro p i
    simpa using Jet.plain (dot (u p) (v p)) 0 0
  | add _ _ ih jh =>
    obtain ⟨a,b,c,ha,hb,hc,h⟩ := ih
    obtain ⟨x,y,z,hx,hy,hz,k⟩ := jh
    refine ⟨_,_,fun p i => c p i+z p i,ha.add hx,hb.add hy,?_,fun p i => (h p i).add (k p i)⟩
    convert hc.add hz using 1; funext; dsimp; ring
  | mul _ _ ih jh =>
    obtain ⟨a,b,c,ha,hb,hc,h⟩ := ih
    obtain ⟨x,y,z,hx,hy,hz,k⟩ := jh
    refine ⟨_,_,fun p i => a p*z p i+x p*c p i+b p i*y p i,ha.mul hx,
      (hy.scale ha).add (hb.scale hx),?_,fun p i => (h p i).mul (k p i)⟩
    convert ((ha.mul hz).add (hx.mul hc)).add (hb.paired hy) using 1; funext; dsimp [dot]; ring

theorem contract (h : Good (more V) f)
    (he : ∀ p i (t : ℂ), f (p,t • basis i) = t^2 * f (p,basis i)) :
    Good V (fun p => f (p,basis false) + f (p,basis true)) := by
  obtain ⟨a,b,c,_,_,hc,hh⟩ := expand h rfl
  have he' (p i) : c p i = f (p,basis i) := by
    simpa only [one_smul] using (hh p i).read (fun t => by simpa using he p i t)
  simpa only [he'] using hc

end Arcs
end Half
