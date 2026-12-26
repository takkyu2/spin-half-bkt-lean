module

public import Half.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform variation estimate in a family of disjoint cells. -/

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


structure Family (T : Mesh X) (J : U → G n ↪ X) (r D : ℝ) : Prop where
  regular : Four (links T)
  gauss : Dom (links T) r
  rp : 0 < r
  squares : ∀ u, Chart T (J u)
  disjoint : Exclusive J
  fee : D ≤ Fintype.card U * ((n:ℝ)^2 / r)

def spanLoss (r t : ℝ) := 1/t + t/r

theorem loss_pos {t : ℝ} (hr : 0 < r) (ht : 0 < t) : 0 < spanLoss r t := by
  unfold spanLoss; positivity

theorem noise_loss {t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    4/t^2 + 4*spanLoss r t ^ 2 + (t^2/r+1)/r ≤ 10*spanLoss r t^2 := by
  unfold spanLoss
  field_simp
  nlinarith [sq_nonneg (t^2),mul_nonneg (sq_nonneg t) hr.le]

variable {f : U → G n → ℝ}

theorem norm_test (J : U → G n ↪ X) (hf : ∀ u y, |f u y| ≤ 1/(n:ℝ)^2) :
    weightSq (fun u => put (J u) (f u)) ≤ Fintype.card U * (1/(n:ℝ)^2) := by
  have hn := NeZero.pos n
  rw [placed_norm,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ _ : G n, (1/(n:ℝ)^2)^2 :=
      sum_le_sum fun y _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf u y) 2
    _ = _ := by rw [sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow]; field_simp

theorem single_cost (j : G n ↪ X) {w : G n → ℝ} (h : ∀ y, |w y| ≤ 1/(n:ℝ)^2) :
    cost (launch j (route w)) ≤ 4 := by
  have hn := NeZero.pos n
  rw [cost_launch,div_le_iff₀ (by norm_num)]
  exact (route_price h).trans (le_of_eq (by field_simp; ring))

theorem Family.spread (h : Family T J r D) (hd : Available (exchange (links T)) r D ρ)
    (hf : ∀ u y, |f u y| ≤ 1/(n:ℝ)^2) (hz : ∀ u, ∑ y, f u y = 0)
    (hh : ∀ u i, |test (put (J u) (f u)) i| ≤ 1/2) :
    ∑ u, meanSquare ρ (put (J u) (f u)) ≤ 20 * spanLoss r n * Fintype.card U := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hr := h.rp
  let q := spanLoss r n
  have hq : 0 < q := loss_pos hr hn
  have ha := coarse h.regular h.gauss hd hr hq.le (h.disjoint.launch (fun u => route (f u))) hh
    (fun u => (h.squares u).drive_route (hz u))
  have hb := norm_test J hf
  have hc := sum_le_sum (s := univ) fun u _ => single_cost (J u) (hf u)
  rw [sum_const,card_univ,nsmul_eq_mul] at hc
  have ht := mul_le_mul_of_nonneg_right (noise_loss hr hn) (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
  have he := div_le_div_of_nonneg_right h.fee hr.le
  apply (mul_le_mul_iff_right₀ hq).mp
  simp only [div_eq_mul_inv] at ht ha hb he
  norm_num at ha
  unfold q at *
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (sq_nonneg (spanLoss r n)),ht,he]

end Polar
end Half
