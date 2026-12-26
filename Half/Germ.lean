module

public import Half.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from paired matrix products to the reflected quantum pressure. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}


open scoped Matrix.Norms.Operator

variable {A B C : Joint X}

theorem Bridge.of_gram (h : Gram A B C) : Bridge A B C := by
  have hd (T : Joint X) : HasDerivAt (fun t : ℝ => 1 + t • T) T 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const T).const_add 1
  exact ⟨_,_,_,by simp,by simp,by simp,hd A,hd B,hd C,fun t ht => Gram.unit.add (h.scale ht)⟩

def sep (a b : M X) := duplicated false a + duplicated true b

theorem drift (a b : M X) :
    Bridge (sep a b) (sep a a) (sep b b) := by
  have hd (u v : M X) : HasDerivAt (fun t : ℝ => two (1+t • u) (1+t • v)) (sep u v) 0 := by
    have h (T : Joint X) : HasDerivAt (fun t : ℝ => 1 + t • T) T 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const T).const_add 1
    simpa only [sep,two,map_add,map_one,map_smul,zero_smul,add_zero,mul_one,one_mul] using!
      (h (duplicated false u)).mul (h (duplicated true v))
  exact ⟨_,_,_,by simp [two],by simp [two],by simp [two],hd a b,hd a a,hd b b,fun _ _ =>
    Gram.atom _ _⟩

theorem Bridge.zero : Bridge (0 : Joint X) 0 0 := by
  simpa only [sep,map_zero,add_zero] using drift (0:M X) 0

theorem Bridge.sum {a b c : E → Joint X} (h : ∀ e, Bridge (a e) (b e) (c e)) :
    Bridge (∑ e, a e) (∑ e, b e) (∑ e, c e) := by
  generalize (univ : Finset E) = s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x).add ih

theorem Bridge.compare (h : Bridge A B C) :
    2 * (exp A).trace ≤ (exp B).trace + (exp C).trace := by
  obtain ⟨F,G,H,a,b,c,d,e,f,g⟩ := h
  have lim {A : Joint X} {F : ℝ → Joint X} (h : HasDerivAt F A 0) (hh : F 0 = 1) :
      Tendsto (fun k => (F (dt k)^k).trace) atTop (𝓝 (exp A).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp (product_limit h hh)
  exact le_of_tendsto_of_tendsto' ((lim d a).const_mul _) ((lim e b).add (lim f c))
    fun k => ((g (dt k) (by unfold dt; positivity)).pow k).schwarz

end Polar
end Half
