module

public import Half.TestLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Equivalence between the strip norm and estimates on dyadic reflected boxes. -/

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


def Charge (hr : Ready r a) (g : a*l ≤ side p)
    (σ : Equiv.Perm U) (f : Panel a U w l → ℝ) (c : ℝ) :=
  ∃ D : ℝ, ∀ᶠ e : ℕ in atTop,
    (law hr g (w*(2*2^e)) false U).Cost (roll (j := 2^e) rfl σ f)
      (D + ((2*2^e : ℕ):ℝ)*c)

theorem copy_sum (σ : Equiv.Perm U) (f : Panel a U w l → ℝ) (j : ℕ) [NeZero j] :
    (kit hr g w U).samples (fun z => Real.exp (f z)) j =
      register r (dim_side hr.ge (w*(2*j))) p false
        (fun z => Real.exp (roll (j := j) rfl σ f z)) := by
  rw [← copies_exp]
  exact tendsto_nhds_unique ((kit hr g w U).limit _ j (NeZero.ne j))
    (repeated hr.nn _ _ σ _ p)

omit [NeZero a] in
theorem rate_scale (w p j : ℕ) (c : ℝ) :
    ((bulk (2*r) p ^ (a*w) * Real.exp c)^2)^j =
      Real.exp (((2*j:ℕ):ℝ)*c) * bulk (2*r) p ^ (a*(w*(2*j))) := by
  rw [← pow_mul,mul_pow,← pow_mul,Real.exp_nat_mul,mul_comm (_ ^ _ : ℝ)]
  simp only [mul_assoc]

theorem charge_iff (σ : Equiv.Perm U) (f : Panel a U w l → ℝ) (c : ℝ) :
    (kit hr g w U).costs f c ↔ Charge hr g σ f c := by
  have hp : 0 ≤ 2*r := by have := hr.nn; positivity
  let K := kit hr g w U
  let R := bulk (2*r) p
  let G := fun z => Real.exp (f z)
  have hh : 0 < K.radius * Real.exp c := mul_pos K.pos (Real.exp_pos _)
  constructor
  · intro h
    obtain ⟨D,hD⟩ := Below.growth h hh (K.limit G)
    refine ⟨D,?_⟩
    filter_upwards [hD] with i hi
    rw [cost_iff,Real.exp_add]
    change (kit hr g w U).samples _ (2^i) ≤ D * ((R ^ (a*w) * Real.exp c)^2)^(2^i) at hi
    unfold R at hi
    rw [copy_sum hr g σ f,rate_scale] at hi
    rw [mul_assoc]
    exact hi.trans (mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D))
      (mul_le_mul_of_nonneg_left (by rw [← dim_side hr.ge (w*(2*2^i))]; exact Cylinder.floor hp _ _)
        (Real.exp_pos _).le) (by exact mul_nonneg (Real.exp_pos _).le (pow_pos (bulk_pos hp _) _).le)
      (Real.exp_pos _).le)
  rintro ⟨D,hD⟩
  refine (K.limit G).below hh ⟨Real.exp D * Real.exp (tax (2*r) p),?_⟩
  filter_upwards [hD] with i hi
  rw [cost_iff,Real.exp_add] at hi
  change (kit hr g w U).samples _ (2^i) ≤ _ * ((R ^ (a*w) * Real.exp c)^2)^(2^i)
  unfold R
  rw [copy_sum hr g σ f,rate_scale]
  have he := Cylinder.price hp (dim a (w*(2*2^i))) p
  refine hi.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  rw [dim_side hr.ge (w*(2*2^i))]
  have hu : (1:ℝ) ≤ ↑(a*(w*(2*2^i))) := by exact_mod_cast (NeZero.one_le : 1 ≤ a*(w*(2*2^i)))
  have hb := Real.exp_le_exp.mpr (div_le_self (tax_nn hp p) hu)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
    (pow_pos (bulk_pos hp _) _).le) (by positivity)).trans_eq (by ring)

end Sheet
end Half
