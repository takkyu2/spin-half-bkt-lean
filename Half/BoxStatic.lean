module

public import Half.BoxScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two static tests bound the signed correlation in the quantum correction. -/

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


structure Pack (T : Mesh X) (J : U → G n ↪ X) (K : ℕ) (r d D : ℝ) : Prop where
  regular : Four (links T)
  gauss : Dom (links T) r
  scale : BoxScale n K r d
  patch : ∀ u, Patch T (J u)
  disjoint : Exclusive J
  fee : D ≤ Fintype.card U

variable {J : U → G n ↪ X} {D d : ℝ}

def C (T : Mesh X) (J : U → G n ↪ X) (ρ : M X) := ∑ u, same T (J u) ρ
def Z (T : Mesh X) (J : U → G n ↪ X) (ρ : M X) := ∑ u, ∑ b, cross T (J u) ρ b

theorem Pack.static (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ)
    (k : G n) (t : Bool) : 0 ≤ (∑ u, charge (links T) ρ (standing (J u) k t)) +
      1/10000 * Fintype.card U := by
  have hh := test_sizes (K := K) h.disjoint T (f := φ k t)
    (v := fun _ _ => 0) (fun y => (abs_phi k t y).trans (by exact_mod_cast h.scale.pos))
    (by intro _ _; rw [abs_zero]; positivity)
  have hz := weak h.regular h.gauss hd h.fee h.scale.fine hh
  have he (j : G n ↪ X) : launch j (fun _ _ => 0) = 0 := by ext; simp [launch,put]
  simpa [he,pairing,cost,drive,standing,hd.toDensity.const] using hz

theorem Pack.compare (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ)
    (k : G n) (z : ℝ) (hz : ∀ b, axis k b = z) :
    0 ≤ C T J ρ + z * Z T J ρ + 1/5000 * Fintype.card U := by
  have hs := sum_le_sum (s := univ) fun t _ => h.static hd k t
  rw [sum_const,sum_add_distrib,sum_comm] at hs
  have he (u : U) := (h.patch u).two ρ k
  simp only [he,hz,← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_ofNat] at hs
  unfold C Z
  linarith

theorem Pack.corr (h : Pack T J K r d D) (hd : Available (exchange (links T)) r D ρ) :
    -(Fintype.card U : ℝ)/5000 ≤ C T J ρ ∧ Z T J ρ ≤ C T J ρ + Fintype.card U / 5000 := by
  obtain ⟨t,ht⟩ := antipode h.scale.even
  have ha := h.compare hd t (-1) (fun b => by rw [axis,ht]; simp)
  have hb := h.compare hd 0 1 (fun b => by rw [axis,sym,χ_zero,Complex.one_re])
  constructor <;> linarith

end Polar
end Half
