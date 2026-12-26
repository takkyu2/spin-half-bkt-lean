module

public import Half.Stripe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The intact stripe pays at least a fixed fraction of its height to one of two deterministic signed tests. -/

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


open Scene (reach)
variable {p : ℕ} {q : ℝ}


def lineTest (m l : ℕ) (q : ℝ) (i : Sites m l) := stripe q i.2

theorem line_power (q : ℝ) :
    power (lineTest m l q) ≤ m*(l*q^2) := by
  unfold power lineTest
  simp only [Fintype.sum_prod_type]
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (stripe_power q) (by positivity)

variable (z : Photo a K m l)

theorem stripe_circuit (hz : ¬broken n z) (h : reach n+1 ≤ l/4) (q : ℝ) :
    test (perfect n) (lineTest m l q) z =
    ↑(l/2-l/4:ℕ) * (q * circuit n z (l/4)) := by
  rw [test,Fintype.sum_prod_type,sum_comm]
  simp only [lineTest,← mul_sum,circuit_eq]
  rw [Modes.residues]
  have hs : Ico (l/4) (l/2) ⊆ range l := fun i hi => mem_range.mpr (by
    have := mem_Ico.mp hi; omega)
  rw [← sum_subset hs (by
    intro y hy he
    simp only [stripe,ZMod.val_natCast_of_lt (mem_range.mp hy),ite_eq_right
      (mt mem_Ico.mpr he),zero_mul]),← Nat.card_Ico,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hy
  rw [stripe,ZMod.val_natCast_of_lt (show y < l by omega),ite_eq_left ⟨h₁,h₂⟩,
    circuit_constant z hz h h₁ h₂]

theorem intact (hz : ¬broken n z) (h : reach n+1 ≤ l/4) (hl : 16 ≤ l) (hq : 0 ≤ q) :
    ∃ b : Bool, l/8*q ≤ test (perfect n) (lineTest m l (spinSign b*q)) z := by
  have hh : (l:ℝ)/8 ≤ (↑(l/2-l/4:ℕ):ℝ) :=
    (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show l ≤ (l/2-l/4)*8 by omega))
  obtain ⟨b,hb⟩ : ∃ b, 1 ≤ spinSign b * circuit n z (l/4) := by
    have he := circuit_abs z n (l/4)
    rcases le_total 0 (circuit n z (l/4)) with he'|he'
    · exact ⟨false,by simpa [spinSign,abs_of_nonneg he'] using he⟩
    exact ⟨true,by simpa [spinSign,abs_of_nonpos he'] using he⟩
  refine ⟨b,?_⟩
  rw [stripe_circuit z hz h,mul_comm (spinSign b),mul_assoc q]
  exact mul_le_mul hh (le_mul_of_one_le_right hq hb) hq (by positivity)


end Vortex

end Sheet
end Half
