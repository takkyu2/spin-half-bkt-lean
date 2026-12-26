module

public import Half.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Alternating horizontal copies in a rectangular measured ensemble. -/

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


structure Ready (r : ℝ) (a : ℕ) : Prop where
  nn : 0 ≤ r
  ge : 4 ≤ a
  even : Even a

set_option exponentiation.threshold 5000 in
omit [NeZero a] in
theorem ready (hr : 2^3500 ≤ r) (ha : Sized r a) : Ready r a := by
  refine ⟨le_trans (by positivity) hr,?_,even_size ha⟩
  obtain ⟨t,he⟩ := ha.1
  rw [he]
  exact le_trans (by norm_num [Polar.width]) (Nat.le_mul_of_pos_right _ (by positivity))

def alt {S : Type} (j : ℕ) [NeZero j] (X Y : S) (i : ZMod (2*j)) :=
  if (lowDigit (show 2*j=2*j from rfl) i) = 0 then X else Y

theorem chain_two {D : Type} [Monoid D] (f : ZMod 2 → D) :
    chain f = f 0 * f 1 := by
  rw [chain,List.ofFn_succ,List.ofFn_succ]
  simp [idx]

theorem chain_alt {D : Type} [Monoid D] (j : ℕ) [NeZero j] (X Y : D) :
    chain (alt j X Y) = (X*Y)^j := by
  rw [chained (show 2*j=2*j from rfl)]
  simp only [chain_two,alt,read_digits,↓reduceIte,one_ne_zero,plain]

def block (h : m = w*q) (σ : Equiv.Perm U) (i : ZMod q) (z : Panel a U m l) :=
  (mirror σ).symm (readSegments _ h z i)

def copies (h : m = w*(2*j)) (σ : Equiv.Perm U)
    (f : Panel a U w l → ℝ) (z : Panel a U m l) :=
  ∏ i, alt j f (f ∘ (mirror σ).symm) i (readSegments _ h z i)

omit [Nonempty U] in
theorem tiled_op (h : m = w*(2*j)) (σ : Equiv.Perm U)
    (f : Panel a U w l → ℝ) (p k : ℕ) (r : ℝ) :
    op p k r (copies h σ f) = (op p k r f * (op p k r f)ᵀ)^j := by
  have he := combined h p k r (alt j f (f ∘ (mirror σ).symm))
  have hu (i) : op p k r (alt j f (f ∘ (mirror σ).symm) i) =
      alt j (op p k r f) (op p k r f)ᵀ i := by
    unfold alt
    split <;> simp only [op_mirror p k r σ]
  simp_rw [hu,chain_alt] at he
  exact he.symm

omit [Nonempty U] in
theorem repeated (hr : 0 ≤ r) (h : m = w*(2*j)) (g : side n = a*m)
    (σ : Equiv.Perm U) (f : Panel a U w l → ℝ) (p : ℕ) :
    Tendsto (fun k => moment (op p k r f) j) atTop
      (𝓝 (register r g p false (copies h σ f))) := by
  simpa only [tiled_op,Form.moment] using unseamed hr g p (copies h σ f)

omit [Fintype U] [Nonempty U] [NeZero l] in
theorem copies_le (h : m = w*(2*j)) (σ : Equiv.Perm U)
    {f g : Panel a U w l → ℝ} (he : ∀ z, |f z| ≤ g z) (z : Panel a U m l) :
    |copies h σ f z| ≤ copies h σ g z := by
  rw [copies,copies,Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  unfold alt
  split <;> exact he _

end Sheet
end Half
