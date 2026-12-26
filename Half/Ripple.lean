module

public import Half.Coating
public import Half.LongStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Alternating horizontal tests of nearest-neighbour observables. -/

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

namespace Sensor

variable {A : Sensor a 2 U} {F : Data a × U → Data a × U → ℝ}


def stepAt (F : Data a × U → Data a × U → ℝ)
    (z : Panel a U m l) (i : Modes.R m l) :=
  F (z i.1 i.2) (z (i.1+1) i.2)

structure Fine (A : Sensor a 2 U) (F : Data a × U → Data a × U → ℝ) : Prop where
  edge : ∀ {l : ℕ} [NeZero l] (y : ZMod l) (z : Panel a U 2 l), A.read y z = F (z 0 y) (z 1 y)
  eqn : ∃ φ, (∀ b, Box.Smooth (φ b)) ∧
    ∀ {m l : ℕ} [NeZero m] [NeZero l], Box.Modelled (stepAt (m:=m) (l:=l) F) φ

def swapSign (i : ZMod (2*j)) : ℝ :=
  if lowDigit (show 2*j=2*j from rfl) i = 0 then 1 else -1

def ripple (h : m = 2*(2*j)) (v : ZMod l → ℝ) (i : Modes.R m l) :=
  if ((digits h).symm i.1).2 = 0 then swapSign ((digits h).symm i.1).1 * v i.2 else 0

omit [Fintype U] [Nonempty U] in
theorem Fine.expand (ha : Fine A F) (h : m = 2*(2*j)) (v : ZMod l → ℝ)
    (z : Panel a U m l) :
    roll h A.left (A.total v) z = ∑ i, ripple h v i * stepAt F z i := by
  rw [roll_eq,Fintype.sum_prod_type,← Equiv.sum_comp (digits h),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have he (u : ZMod 2 → ℝ) : ∑ x, u x = u 0 + u 1 := by
    rw [← Equiv.sum_comp (idx 2),Fin.sum_univ_two]
    rfl
  have hn := digits_next h i 0 (by decide)
  rw [zero_add] at hn
  simp only [he,ripple,Equiv.symm_apply_apply,ite_true,one_ne_zero,ite_false,zero_mul,
    sum_const_zero,add_zero,stepAt,← hn,total]
  refine sum_congr rfl fun y _ => ?_
  have hu (s : Panel a U 2 l) : A.read y ((mirror A.left).symm s) = - A.read y s := by
    simpa using (congrArg Neg.neg (A.skew y ((mirror A.left).symm s))).symm
  unfold part swapSign
  split <;> simp only [hu,ha.edge,segments,one_mul,neg_mul,mul_neg]

omit [NeZero m] in
theorem allow_ripple (h : m = 2*(2*j)) [NeZero m] (v : ZMod l → ℝ)
    (hv : power v ≤ r/(10^86*10^21)) : Box.Allow r (ripple h v) := by
  intro i
  refine le_trans ?_ hv
  exact sum_le_sum fun y _ => by
    dsimp only [ripple,swapSign]
    split_ifs <;> simp [sq_nonneg]

theorem Fine.charge (ha : Fine A F) (hc : cold r a) (hd : Dyad l) (hl : (l:ℝ) ≤ 10^27*r)
    (v : ZMod l → ℝ) (hv : power v ≤ r/(10^86*10^21)) :
    expense hr (A.total v) 1 := by
  obtain ⟨φ,hs,hφ⟩ := ha.eqn
  unfold expense
  rw [charge_iff hr _ A.left]
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop (100+l)] with e he
  let m := 2*(2*2^e)
  have ht := Nat.lt_two_pow_self (n:=e)
  have hm : 100 ≤ (m:ℝ) := by exact_mod_cast (show 100 ≤ m by unfold m; omega)
  obtain ⟨i,hi⟩ := hd.part (Dyad.two.mul (Dyad.two.mul (.power e))) (by omega)
  have hv' := Box.price hr hc hl hd ⟨2^i,hi⟩ hm (allow_ripple (m:=m) (j:=2^e) rfl v hv) hs hφ
  apply hv'.mono
  · intro z; rw [ha.expand]
  push_cast
  linarith


end Sensor

end Sheet
end Half
