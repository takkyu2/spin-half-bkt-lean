module

public import Half.Strict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spin one-half and hard-core bosons. Normalization in the physical units of the problem. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix
open scoped Matrix

variable {n : ℕ}

theorem xybond (e : Bond n) : spinX (tip e) * spinX e.1 + spinY (tip e) * spinY e.1 =
    (1/2 : ℂ) • complexify (hop 0 (e,true) + hop 0 (e,false)) := by
  change ((1/2:ℂ) • complexify (sx 0 (tip e))) * ((1/2:ℂ) • complexify (sx 0 e.1)) +
    ((-Complex.I/2) • complexify (sr 0 (tip e))) * ((-Complex.I/2) • complexify (sr 0 e.1)) = _
  rw [planar_edge,complexify_smul,map_sub,map_mul,map_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show -Complex.I / 2 * (-Complex.I / 2) = -((1/2:ℂ)*(1/2)) by
    rw [div_mul_div_comm,neg_mul_neg,Complex.I_mul_I]; ring,neg_smul,sub_eq_add_neg]

theorem xy_eq (n : ℕ) (J : ℝ) : (H 0 n (J/2)).map Complex.ofReal = xy n J := by
  change complexify _ = _
  rw [H,complexify_smul,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,xy,xybond,← Finset.smul_sum,← map_sum,smul_smul,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,one_mul,neg_mul]

theorem occ_eq (x : Site n) : pair 0 x x = occ x := by
  rw [pair,pm_diagonal,occ]
  congr 1
  funext σ
  have hi := (σ x).isLt
  rcases (show (σ x).val = 0 ∨ (σ x).val = 1 by omega) with h|h <;> norm_num [upDown,h]

theorem vacant (x : Site n) : lower 0 x * raise 0 x + occ x = 1 := by
  rw [mp_diagonal,occ]
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    have hi := (σ x).isLt
    rcases (show (σ x).val = 0 ∨ (σ x).val = 1 by omega) with h|h <;> norm_num [downUp,h]
  simp [h]

theorem nilpotent (x : Site n) : raise 0 x ^ 2 = 0 := by
  ext σ τ
  rw [sq,Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro ρ _
  by_cases ha : raise 0 x σ ρ = 0
  · rw [ha,zero_mul]
  have hb : raise 0 x ρ τ = 0 := by
    by_contra he
    have := (raise_cond he).1
    have := (raise_cond ha).1
    have := (σ x).isLt
    omega
  rw [hb,mul_zero]

theorem half_filled {J β : ℝ} (hj : 0 < J) (hb : 0 < β) (x : Site n) :
    (heat 0 n J β * occ x).trace / Z 0 n J β = 1/2 := by
  have he : heat 0 n J β = evol 0 n (β*J) := heat_eq ..
  have hf := pm_flip 0 (β*J) x x
  rw [occ_eq,← he] at hf
  have hs := congrArg (fun A => (heat 0 n J β * A).trace) (vacant x)
  rw [mul_add,trace_add,hf,mul_one] at hs
  rw [div_eq_iff (Z_pos hj.le hb.le 0 n).ne',Z]
  linarith

theorem green_units (J β : ℝ) (x : Site n) : G 0 (J/2) β x = green (β*J) x := by
  have he : heat 0 n (J/2) β = heat 0 n (1/2) (β*J) := by
    rw [heat_eq,heat_eq,show β*(J/2) = β*J*(1/2) by ring]
  rw [green,G,G,Z,Z,he]

theorem twist_units (J β : ℝ) (n : ℕ) (i : Bool) :
    twistedZ 0 n (J/2) β i = twist (β*J) n i := by
  funext θ
  rw [twist,square_box,square_box,show β*(J/2) = β*J*(1/2) by ring]

theorem microscopic_proof : Microscopic := by
  refine ⟨by norm_num [spin],fun n => ⟨card_state 0 n,card_bond n,tip_ne,
    fun _ _ => ordered_bond,reverse_impossible,fun x =>
      ⟨nilpotent x,occ_eq x,vacant x,?_⟩,fun _ _ => ladder_comm 0,
      fun J β hj hb => ⟨by ring,H_nonzero (by positivity) _ _,xy_eq _ _,
        fun x => ⟨half_filled (by positivity) hb x,green_units ..⟩,fun i =>
          ⟨twist_units ..,?_⟩⟩⟩⟩
  · intro σ τ
    rw [raise,Matrix.of_apply]
    split
    · rename_i h
      have := (σ x).isLt
      have ht : (τ x).val = 0 := by omega
      norm_num [ht]
    · rfl
  rw [U,stiff,twist_units]

end Half
