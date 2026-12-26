module

public import Half.BandSum
public import Half.Tame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Each surviving, uncrowded and unblocked centre can choose a sign and a subset paying for its full length of scales. -/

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


def isolated (n : ℕ) (i : Sites m l) (z : Photo a K m l) :=
  active n i z ∧ ¬blocked n i z ∧ ¬crowded n i z

def award (i : Sites m l) (g : Signs n) (d : Band n) (z : Photo a K m l) :=
  test (tally (lag n) false) (weight i g d false) z +
  test (tally (lag n) true) (weight i g d true) z

theorem sign_choice (h : Big n) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l)
    (z : Photo a K m l) (hz : isolated n i z) :
    ∃ g : Signs n, (n:ℝ)/100 ≤ ∑ d, award i g d z := by
  let T := freeBands n i z
  let g : Signs n := (polarity n i z,fun d => decide (d ∈ T))
  refine ⟨g,?_⟩
  rw [← sum_subset (subset_univ T) (by
    intro d _ hd
    simp [award,test,weight,g,hd])]
  refine (enough_bands h z hz.2.2).trans ?_
  change (T.card:ℝ) ≤ _
  rw [← mul_one (T.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun d hd => ?_)
  have ht := band_circulation (i:=i) (d:=d) z h hm hl (mem_filter.mp hd).2 hz.1 hz.2.1
  simp only [award,test,weight,g,decide_eq_true hd,↓reduceIte,mul_assoc,← mul_sum,← mul_add]
  exact le_trans (by norm_num) ht

def reward (f : ι → Sites m l) (g : ι → Signs n) (z : Photo a K m l) :=
  test (tally (lag n) false) (profile f g false) z +
  test (tally (lag n) true) (profile f g true) z

theorem reward_eq (f : ι → Sites m l) (g : ι → Signs n) (z : Photo a K m l) :
    reward f g z = ∑ i, ∑ d, award (f i) (g i) d z := by
  simp only [reward,profile,test,sum_mul,award]
  conv_rhs => rw [← Fintype.sum_prod_type']
  rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (ι × Band n))),← sum_add_distrib]

theorem reward_choice (h : Big n) (hm : gapSize n ≤ m) (hl : gapSize n ≤ l)
    (z : Photo a K m l) (hz : ∀ i, isolated n (f i) z) :
    ∃ g : ι → Signs n, (n:ℝ)/100*Fintype.card ι ≤ reward f g z := by
  choose g hg using fun i => sign_choice h hm hl z (hz i)
  refine ⟨g,?_⟩
  rw [reward_eq,mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun i _ => hg i


end Vortex

end Sheet
end Half
