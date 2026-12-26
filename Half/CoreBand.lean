module

public import Half.LongStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The transfer of an insertion with two blank half strips. -/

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


variable {s : ℕ} [NeZero s]

omit [Nonempty U] in
theorem concatenated (h : m = q+w) (p k : ℕ) (r : ℝ)
    (f : Panel a U q l → ℝ) (b : Panel a U w l → ℝ) :
    op p k r (fun z : Panel a U m l => f (cut h z).1 * b (cut h z).2) =
    op p k r f * op p k r b := by
  simp only [op_eq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,← Fintype.sum_prod_type' (fun u v => f u • slab p k r u * (b v • slab p k r v))]
  refine Fintype.sum_equiv (sectionEquiv _ h) _ _ fun z => ?_
  rw [split_at,Matrix.smul_mul,Matrix.mul_smul,smul_smul,slab,append h]
  rfl

def center (_h : w = 2*q) (_e : s = w*2) (z : Panel a U s l) : Panel a U w l :=
  fun x => z ↑(q+x.val)

def sleeve (p : ℕ) (r : ℝ) (a q : ℕ) (k : ℕ) := bare p k r ^ (a*q)

theorem padding (h : w = 2*q) (e : s = w*2) (f : Panel a U w l → ℝ) (k : ℕ) :
    (kit hr g w U).padded (sleeve p r a q) f k =
      op p k r (fun z => Real.exp (f (center h e z))) := by
  have h₁ : s = (q+w)+q := by omega
  have h₂ : q+w = q+w := rfl
  let b : Panel a U w l → ℝ := fun z => Real.exp (f z)
  have hq : sleeve p r a q k = op p k r (1 : Panel a U q l → ℝ) :=
    (op_one hr.even g k r).symm
  change sleeve p r a q k * op p k r b * sleeve p r a q k = _
  rw [hq,← concatenated h₂,← concatenated h₁]
  simp only [Pi.one_apply,one_mul,mul_one]
  exact congrArg _ (funext fun z => by
    apply congrArg Real.exp
    apply congrArg f
    funext x
    have ht : q+x.val < q+w := Nat.add_lt_add_left x.val_lt _
    change z (↑((↑(q+x.val) : ZMod (q+w)).val)) = z _
    rw [ZMod.val_natCast_of_lt ht])

theorem padded_limit (h : w = 2*q) (e : s = w*2) (f : Panel a U w l → ℝ)
    (j : ℕ) [NeZero j] :
    Tendsto (fun k => Form.moment ((kit hr g w U).padded (sleeve p r a q) f k) j) atTop
      (𝓝 (sample hr p (fun z => Real.exp (f (center h e z))) j)) := by
  simp only [padding hr g h e f]
  exact sample_limit hr _ _ j (NeZero.ne _)

theorem sleeve_limit (hr : 0 ≤ r) (p a q j : ℕ) (e : side n = a*q*j) :
    Tendsto (fun k => (sleeve p r a q k ^ j).trace) atTop (𝓝 (freeZ 0 (2*r) n p)) := by
  simp only [sleeve,← pow_mul,← e]
  exact bare_limit hr _ _

end Sheet
end Half
