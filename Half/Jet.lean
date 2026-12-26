module

public import Half.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract a quadratic coefficient without counting paths. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


def Jet (f : ℂ → ℂ) (a b c : ℂ) : Prop :=
  ∃ d : ℂ → ℂ, Continuous d ∧ ∀ t : ℂ, f t = a + t*b + t^2*c + t^3*d t

variable {f g : ℂ → ℂ} {a b c x y z : ℂ}

theorem Jet.plain (a b c : ℂ) : Jet (fun t => a+t*b+t^2*c) a b c :=
  ⟨fun _ => 0,continuous_const,fun t => by ring⟩

theorem Jet.add (h : Jet f a b c) (k : Jet g x y z) :
    Jet (fun t => f t + g t) (a+x) (b+y) (c+z) := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨e,_,hj⟩ := k
  refine ⟨fun t => d t + e t,by fun_prop,fun t => ?_⟩
  dsimp
  rw [he,hj]; ring

theorem Jet.mul (h : Jet f a b c) (k : Jet g x y z) :
    Jet (fun t => f t * g t) (a*x) (a*y+x*b) (a*z+x*c+b*y) := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨e,_,hj⟩ := k
  refine ⟨fun t => b*z+c*y+t*c*z + d t*(x+t*y+t^2*z) +
    (a+t*b+t^2*c+t^3*d t)*e t,by fun_prop,fun t => ?_⟩
  dsimp
  rw [he,hj]; ring

theorem Jet.read (h : Jet f a b c) (he : ∀ t, f t = t^2 * f 1) : c = f 1 := by
  obtain ⟨d,hd,hh⟩ := h
  have ha : a = 0 := by simpa [hh] using he 0
  subst a
  have H (t : ℂ) (ht : t ≠ 0) : b + t*c + t^2*d t = t * f 1 := by
    apply mul_left_cancel₀ ht
    linear_combination (hh t).symm.trans (he t)
  have aux (u v : ℂ → ℂ) (hu : Continuous u) (hv : Continuous v)
      (h : ∀ t, t ≠ 0 → u t = v t) : u 0 = v 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hu.continuousWithinAt (s := {0}ᶜ))
      hv.continuousWithinAt (eventually_mem_nhdsWithin.mono h)
  have hb : b = 0 := by
    simpa using aux _ _ (by fun_prop) (by fun_prop) H
  subst b
  have G (t : ℂ) (ht : t ≠ 0) : c+t*d t = f 1 := by
    apply mul_left_cancel₀ ht
    linear_combination H t ht
  simpa using aux _ _ (by fun_prop) (by fun_prop) G

end Arcs
end Half
