module

public import Half.BoxPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Linear tests on every scale and the small-energy condition per column. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}

namespace Box

local notation "Sites" => Modes.R

variable [NeZero n] [NeZero p] {Ω : Type} [Fintype Ω] {P : Mass Ω}
  (h : m = q*n) (k' : l = q*p) {C V : ℝ}


structure Rate (P : Mass Ω) (T : Ω → Sites m l → ℝ) (F : Ω → Field m l)
    (v : Sites m l → ℝ) (r : ℝ) : Prop where
  root : P.Linear (fun x z => T z x) 1 v
  column : ∀ i, ∑ y, v (i,y) ≤ 1/10^86
  edge : ∀ b d, P.Linear (fun x z => diff d (F z b) x) 1 (fun _ => 10^21/r)

variable {T : Ω → Sites m l → ℝ} {F : Ω → Field m l} {v : Sites m l → ℝ}

theorem Rate.sum (H : Rate P T F v r) : ∑ i, v i ≤ m/10^86 := by
  rw [Fintype.sum_prod_type]
  apply le_trans (sum_le_sum fun i _ => H.column i)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Rate.block (H : Rate P T F v r) :
    P.Linear (fun x z => total h k' (T z) x) 1 (total h k' v) := by
  have ht := H.root.array (tiled h k') (fun _ => 1)
  simpa only [one_mul,one_pow,mul_one] using! ht

theorem Rate.sub (H : Rate P T F v r) (x : Sites n p) :
    total h k' v x ≤ q/10^86 := by
  rw [total,Fintype.sum_prod_type]
  have he (i : ZMod q) :
      ∑ j : ZMod q, v (cell h k' x (i,j)) ≤ 1/10^86 := by
    apply le_trans _ (H.column (digits h (x.1,i)))
    let f (j : ZMod q) := digits k' (x.2,j)
    have hf : Function.Injective f :=
      fun _ _ h => (Prod.mk.inj ((digits k').injective h)).2
    refine le_trans (sum_image (s:=univ) (f := fun y => v (digits h (x.1,i),y)) hf.injOn).symm.le ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => H.root.nn _)
  refine le_trans (sum_le_sum fun i _ => he i) ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Rate.slope (H : Rate P T F v r) (b d : Bool) :
    P.Linear (fun x z => diff d (mean h k' (F z b)) x) 1 (fun _ => 10^21/r) :=
  mean_linear h k' d (fun z => F z b) (H.edge b d)

theorem block_cost {I : Type} [Fintype I] {X : I → Ω → ℝ} {v : I → ℝ}
    (H : P.Linear X 1 v) (Q : Mass.Witness P)
    (hc : 0 ≤ c) (he : ∀ i, 4*c*v i ≤ 1/2)
    (hd : 4*c*(∑ i,v i) ≤ d) :
    Q.E (fun z => c * power (fun i => X i z)) ≤ 1+d+Q.loss := by
  have ht := Q.bill (H.square (fun _ => c) (fun _ => hc) he)
  simp only [power,Finset.mul_sum]
  rw [Finset.mul_sum] at hd
  exact ht.trans (by linarith)

end Box

end Sheet
end Half
