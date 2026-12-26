module

public import Half.Current
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Gaussian moment bound for the linear differences of one measured component. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}

variable {a m l : ℕ} [NeZero a] [NeZero m] [NeZero l] [NeZero p]

variable {J : U → G n ↪ X} {D : ℝ}

variable {P : Mesh U} {M₀ : X → Bool}


omit [Fintype X] [DecidableEq X] [Fintype U] in
theorem tax_limit {q : U → ℝ} (h : Layout T P J) (m : X → Bool) (b c : Bool)
    (hq : ∀ u, |q u| ≤ (n:ℝ)^2 / 8) :
    ∀ e, tax (links T) (liftWeights h m c (divg (P b) q)) e ≤ 1 := by
  have hn := NeZero.pos n
  have hh (x : X) : |liftWeights h m c (divg (P b) q) x| ≤ 1/4 := by
    obtain ⟨⟨u,y⟩,rfl⟩ := h.cover.2 x
    simp only [liftWeights,h.copy_here,abs_mul]
    have ht : |divg (P b) q u| ≤ (n:ℝ)^2/4 :=
      (abs_sub ..).trans (by linarith [hq u, hq ((P b).symm u)])
    refine (mul_le_mul ht (select_size ..) (abs_nonneg _) (by positivity)).trans ?_
    unfold unitMass
    exact le_of_eq (by field_simp)
  intro e
  unfold tax
  linarith [hh (links T e false),hh (links T e true)]

omit [DecidableEq X] in
theorem linear_price (h : Layout T P J) (m : X → Bool) (b c : Bool) (q : U → ℝ)
    (hf : Four (links T)) (hr : 0 < r) (hn : Sized r n) :
    (r * cost (jointSource h m c b q r) +
      r * price (tax (links T) (liftWeights h m c (divg (P b) q))))/3 ≤
        (10^20/r) * ∑ u, q u^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht := (tax_cost hf _).trans (mul_le_mul_of_nonneg_left
    ((coord_norm h m c (divg (P b) q)).trans
      (mul_le_mul_of_nonneg_left (diff_price (P b) q) (by positivity))) (by norm_num))
  calc
    _ ≤ (r * (9/r^2*(∑ u, q u^2)) +
          r*(64*(1/(n:ℝ)^2 * (4*∑ u, q u^2))))/3 := by
      gcongr
      exact together_price ..
    _ = (r * (9/r^2+256/(n:ℝ)^2)/3) * ∑ u, q u^2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith only [pow_le_pow_left₀ hr.le hn.2.2.le 2,sq_nonneg (n:ℝ)]

def dipole (P : Mesh U) (J : U → G n ↪ X) (m : X → Bool) (b c : Bool) (q : U → ℝ) (i : State X) :=
  ∑ u, q u * (component m (J u) c i - component m (J (P b u)) c i)

theorem grad_small (h : Layout T P J) (hm : ∀ u, Balanced M₀ (J u))
    (hf : Four (links T)) (hk : Dom (links T) r) (hr : 0 < r) (hn : Sized r n)
    (b c : Bool) {q : U → ℝ} (hq : ∀ u, |q u| ≤ (n:ℝ)^2 / 8) :
    ∑ i, law (links T) r M₀ i * Real.exp (dipole P J M₀ b c q i / 3) ≤
      2 * Real.exp ((10^20/r) * ∑ u, q u^2) := by
  have he := color_mgf hr.le hk (lift_color h M₀ c (divg (P b) q)) (together_id h hm c b q hr)
    (tax_limit h M₀ b c hq)
  simp only [lift_test,diff_sum] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (linear_price h M₀ b c q hf hr hn)) (by norm_num))

end Polar
end Half
