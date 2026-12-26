module

public import Half.BandWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Uniform amplitude and energy of the combined tests at any collection of separated centres. -/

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


def profile (f : ι → Sites m l) (g : ι → Signs n) (b : Bool) (u : Sites m l) :=
  ∑ p : ι × Band n, weight (f p.1) (g p.1) p.2 b u

theorem profile_at (h : Big n) (hf : Spread (gapSize n) f) (g : ι → Signs n)
    (b : Bool) (u : Sites m l) :
    |profile f g b u| ≤ 1/(2:ℝ)^(n/2) ∧
    profile f g b u ^ 2 = ∑ p : ι × Band n, weight (f p.1) (g p.1) p.2 b u ^ 2 := by
  let W (p : ι × Band n) := weight (f p.1) (g p.1) p.2 b u
  change |∑ p, W p| ≤ _ ∧ (∑ p, W p)^2 = ∑ p, W p^2
  by_cases he : ∀ p, W p = 0
  · simp only [he,sum_const_zero,abs_zero,zero_pow (by decide : 2 ≠ 0)]
    exact ⟨by positivity,trivial⟩
  push Not at he
  obtain ⟨p,hp⟩ := he
  have hh (q) (_ : q ∈ univ) (hq : q ≠ p) : W q = 0 :=
    by_contra fun hx => hq (distinct_weights (p:=q) (q:=p) h hf g hx hp)
  rw [sum_eq_single_of_mem p (mem_univ _) hh,
    sum_eq_single_of_mem p (mem_univ _) (fun q hq he => by rw [hh q hq he]; norm_num)]
  refine ⟨(weight_abs ..).trans ?_,rfl⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (sizes h p.2).1)

theorem profile_power (h : Big n) (hf : Spread (gapSize n) f) (g : ι → Signs n) (b : Bool) :
    power (profile f g b) ≤ 121*n*(Fintype.card ι:ℝ) := by
  rw [power]
  simp_rw [(profile_at h hf g b _).2]
  rw [sum_comm]
  apply le_trans (sum_le_sum (g:=fun _ => (121:ℝ)) (fun p _ => weight_power ..))
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have he : ((n/32:ℕ):ℝ) ≤ n := by exact_mod_cast (show n/32 ≤ n by omega)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]


end Vortex

end Sheet
end Half
