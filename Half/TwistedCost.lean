module

public import Half.StageAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Sum all costs of the completed circulation and bound the mass of the two good signs. -/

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


open Scene (reach)
variable {p : ℕ} {q : ℝ}


variable {M : ℕ}


namespace Stage
open Real

variable (H : Stage ρ a n m l p)
include H

theorem exponential (hr : Ready ρ a) (hc : cold ρ a) (hK : 2^n ≤ K)
    (hq : |q| = thrust ρ m) :
    (law hr H.fits m true (Label K)).Cost (applyLine (perfect n) q) (3*ρ/10^174) := by
  have hp := hc.pos
  have ha := a_lb hc
  have hs := scale_sum a n
  have hh : 1 / (a:ℝ) ≤ 1 / 10^850 :=
    one_div_le_one_div_of_le (by norm_num) ha
  have ht := combine (p:=law hr H.fits m true (Label K)) n (Y:=applyLine (perfect n) q)
    (X:=applyLine rawLink q) (F:=fun k z => -4*applyLine (layerOn k) q z)
    (fun k => (scale a k:ℝ)) (fun k => scale_pos a k)
    (hs.trans (hh.trans (by norm_num))) (by positivity : (0:ℝ) ≤ 2*ρ/10^174)
    (H.angular hr hc K hq) (B:=64*ρ)
    (fun k hk => (H.correction hr hc hK hk hq).weaken
      (add_le_add (by linarith only [seed_large hc]) (H.leakage hr.nn (NeZero.pos _) (NeZero.pos _))))
    (stripe_series n q)
  exact ht.weaken (by linarith only [mul_le_mul_of_nonneg_right (hs.trans hh) hp.le,hp])

omit [NeZero a] [NeZero l] in
theorem return_size (hc : cold ρ a) :
    7*ρ/10^174 ≤ (l:ℝ)/8*thrust ρ m := by
  unfold thrust
  have hp := hc.pos
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have he : (m:ℝ) ≤ 16*l := by exact_mod_cast H.aspect
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) l]

theorem intact_bound (hr : Ready ρ a) (hc : cold ρ a) (hK : 2^n ≤ K) :
    (law hr H.fits m true (Label K)).chance (fun z => ¬broken n z) ≤
      2 * exp (-(4*ρ/10^174)) := by
  let P := law hr H.fits m true (Label K)
  let F b : Photo a K m l → ℝ := applyLine (perfect n) (spinSign b * thrust ρ m)
  let A (b : Bool) (z : Photo a K m l) := 7*ρ/10^174 ≤ F b z
  have ht (b : Bool) : P.chance (A b) ≤ exp (-(4*ρ/10^174)) := by
    have he : |spinSign b * thrust ρ m| = thrust ρ m := by
      rw [abs_mul,spin_abs,one_mul,abs_of_pos (thrust_pos hc.pos m)]
    refine ((H.exponential hr hc hK he).markov (a:=7*ρ/10^174) (fun _ h => h)).trans ?_
    rw [exp_le_exp]; linarith only [hc.pos]
  have he (z : Photo a K m l) (hz : ¬broken n z) : ∃ b, A b z := by
    obtain ⟨b,h⟩ := intact z hz H.interior H.many (thrust_pos hc.pos m).le
    exact ⟨b,(H.return_size hc).trans h⟩
  refine (P.cover _ A he).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (ht true) (ht false)

end Stage


end Vortex

end Sheet
end Half
