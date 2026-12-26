module

public import Half.GroupLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Testing exponential costs against a single normalized tilted state. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mass

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] {C c d : ℝ}
  {P : Mass Ω} {X : I → Ω → ℝ} {v : I → ℝ}


structure Witness (P : Mass Ω) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ {f g : Ω → ℝ}, (∀ i, f i ≤ g i) → E f ≤ E g
  unit : ∀ c : ℝ, E (fun _ => c) = c
  loss : ℝ
  bill : ∀ {f c}, P.Cost f c → E f ≤ c + loss

theorem check (P : Mass Ω) (f : Ω → ℝ)
    (h : ∀ Q : Witness P, Q.E f ≤ c + Q.loss) : P.Cost f c := by
  by_contra hn
  have ht : Real.exp c < P.sumExp f := lt_of_not_ge hn
  let Z := P.sumExp f
  have hz : 0 < Z := (Real.exp_pos _).trans ht
  let v (i) := P.val i * Real.exp (f i) / Z
  have hv (i) : 0 ≤ v i := div_nonneg (mul_nonneg (P.nn i) (Real.exp_pos _).le) hz.le
  let E : (Ω → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun g => ∑ i, v i * g i
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
  have he (c : ℝ) : E (fun _ => c) = c := by
    change ∑ i, v i*c = _
    unfold v
    rw [← Finset.sum_mul,← Finset.sum_div]
    change Z/Z*c = c
    rw [div_self hz.ne',one_mul]
  have hb {g : Ω → ℝ} {d : ℝ} (hg : P.Cost g d) :
      E g ≤ d + (E f - Real.log Z) := by
    let u (i) := g i-d-(f i-Real.log Z)
    have h₁ (i) : v i * (u i+1) ≤ P.val i * Real.exp (g i-d) := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hv i)).trans_eq ?_
      unfold u
      rw [Real.exp_sub,Real.exp_sub (f i),Real.exp_log hz]
      unfold v
      have := Real.exp_pos (f i)
      field_simp
    have h₂ := (sum_le_sum (s:=univ) fun i _ => h₁ i).trans hg.center
    have h₃ := he 1
    change ∑ i, v i * 1 = 1 at h₃
    change ∑ i, v i*g i ≤ d + ((∑ i, v i*f i)-_)
    have h₄ : ∑ i, v i*d = d := he _
    have h₅ : ∑ i, v i*Real.log Z = Real.log Z := he _
    simp only [u,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,h₃,h₄,h₅] at h₂
    linarith
  have hu := h ⟨E,fun h => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hv i),
    he,E f-Real.log Z,hb⟩
  have hl : c < Real.log Z := (Real.lt_log_iff_exp_lt hz).mpr ht
  change E f ≤ c+(E f-Real.log Z) at hu
  linarith

namespace Witness
variable (Q : Witness P)

theorem nn : 0 ≤ Q.loss := by
  have he := Q.bill (Mass.zero P)
  rw [Q.unit,zero_add] at he; exact he

theorem add (f g : Ω → ℝ) : Q.E (fun z => f z + g z) = Q.E f + Q.E g := map_add Q.E _ _
theorem mul (c : ℝ) (f : Ω → ℝ) : Q.E (fun z => c * f z) = c * Q.E f := map_smul Q.E _ _
theorem sum (f : I → Ω → ℝ) : Q.E (fun z => ∑ i, f i z) = ∑ i, Q.E (f i) := by
  rw [← map_sum]
  exact congrArg Q.E (funext fun z => (Finset.sum_apply _ _ _).symm)

end Witness

end Mass
end Half
