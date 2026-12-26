module

public import Half.Tame
public import Half.Tiers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Summable splitting of a finite sequence of exponential tests. -/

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


variable {Ω : Type} [Fintype Ω] {p : Mass Ω}

theorem combine (n : ℕ) {Y X : Ω → ℝ} {F : ℕ → Ω → ℝ} (w : ℕ → ℝ)
    (hp : ∀ k, 0 < w k) (hs : ∑ k ∈ range n, 1 / w k ≤ 1/2)
    (hc : 0 ≤ C)
    (h₀ : p.Cost (fun z => 2*X z) C)
    (h : ∀ k < n, p.Cost (fun z => w k * F k z) (C+B))
    (he : ∀ z, Y z = X z + ∑ k ∈ range n, F k z) :
    p.Cost Y (C+(∑ k ∈ range n, 1/w k)*B) := by
  let q : Option (Fin n) → ℝ := fun i => i.elim 2 fun j => w j.val
  let f : Option (Fin n) → Ω → ℝ := fun i => i.elim X fun j => F j.val
  let c : Option (Fin n) → ℝ := fun i => i.elim C fun _ => C+B
  have hq (i) : 0 < q i := by cases i <;> [exact two_pos; exact hp _]
  have hf (i) : p.Cost (fun z => q i * f i z) (c i) := by
    cases i with
    | none => exact h₀
    | some i => exact h _ i.isLt
  rw [← Fin.sum_univ_eq_sum_range] at hs ⊢
  refine p.holder (fun i => 1/q i) (fun i => (one_div_pos.mpr (hq _)).le) ?_
    (fun i z => q i * f i z) c hf ?_ ?_
  · rw [Fintype.sum_option]
    change 1/2+(∑ i : Fin n, 1 / w i) ≤ 1
    linarith
  · intro z
    simp only [one_div,inv_mul_cancel_left₀ (hq _).ne',Fintype.sum_option]
    rw [he,← Fin.sum_univ_eq_sum_range]
    exact le_rfl
  rw [Fintype.sum_option]
  change 1/2*C + (∑ i : Fin n, 1/w i*(C+B)) ≤ _
  rw [← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right hs hc]

theorem tier_rec (k : ℕ) : tier (k+1) = 2*tier k := by
  rw [tier,tier,show k+1+20 = k+20+1 by omega,pow_succ']

theorem tiers_sum (n : ℕ) : ∑ k ∈ range n, 1/(tier k:ℝ) ≤ 1/2 := by
  have h (n : ℕ) : (∑ k ∈ range n, 1/(tier k:ℝ)) + 2/tier n = 2/tier 0 := by
    induction n with
    | zero => rw [range_zero,sum_empty,zero_add]
    | succ n ih =>
      rw [sum_range_succ,tier_rec,Nat.cast_mul,Nat.cast_ofNat,← ih]
      have hp : 0 < (tier n:ℝ) := by positivity
      generalize (tier n:ℝ) = t at hp ⊢
      field_simp
      ring
  have hh := h n
  have hn : 0 ≤ 2/(tier n:ℝ) := by positivity
  have ht : 2/(tier 0:ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [tier_large' 0])
  linarith


end Vortex

end Sheet
end Half
