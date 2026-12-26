module

public import Half.Marginal
public import Half.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fourier representation of the static response at all allowed momenta. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix
open Cylinder

namespace Wave

variable {N l m i j u : ℕ} {q r : ℝ}


def allowed (n : ℕ) (q : ℝ) := ∃ d : ℤ, q * side n = d * (2*Real.pi)

def cs (q : ℝ) (i : ℕ) := Real.cos (q * i)

def pol (c : ℝ) (n p : ℕ) (q : ℝ) := mode c n p (wave q) * side p / side n

theorem first_allowed (n : ℕ) : allowed n (first n) := by
  refine ⟨1,?_⟩
  rw [first,div_mul_cancel₀ _ (side_pos _).ne',Int.cast_one,one_mul]

theorem pi_allowed (hn : side n = 2*m) : allowed n Real.pi := by
  refine ⟨m,?_⟩
  rw [hn]; push_cast; ring

theorem cs_mirror (hq : allowed n q) (hi : i ≤ side n) : cs q (side n-i) = cs q i := by
  obtain ⟨d,hd⟩ := hq
  rw [cs,cs,Nat.cast_sub hi,mul_sub,hd,sub_eq_neg_add,Real.cos_add_int_mul_two_pi,Real.cos_neg]

theorem on_cycle (hq : allowed n q) (x z : Coord n) :
    Real.cos (wave q (x+z) - wave q x) = cs q z.val := by
  obtain ⟨d,hd⟩ := hq
  rw [wave,wave,cs]
  rcases lt_or_ge (x.val+z.val) (side n) with h|h
  · rw [ZMod.val_add_of_lt h,Nat.cast_add,mul_add,add_sub_cancel_left]
  rw [ZMod.val_add_of_le h,Nat.cast_sub h,Nat.cast_add,mul_sub,mul_add,hd,
    show q*x.val+q*z.val-d*(2*Real.pi)-q*x.val = q*z.val - d*(2*Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi]

theorem rod_shift (x z : Coord n) (p k : ℕ) (c : ℝ) :
    avg c n p k (fun a => rod (vRoll a x) * rod (vRoll a (x+z))) =
    avg c n p k (fun a => rod (vRoll a 0) * rod (vRoll a z)) := by
  rw [← average_shift x (fun a : Web n p k => rod (vRoll a 0) * rod (vRoll a z))]
  change _ = avg c n p k (fun a => rod (vRoll a (x+0)) * rod (vRoll a (x+z)))
  rw [add_zero]

theorem expand (hq : allowed n q) (c : ℝ) (p k : ℕ) :
    avg c n p k (amp (wave q)) * side p / side n =
      ∑ x : Coord n, cs q x.val * rows p k c x := by
  have he (a : Web n p k) : amp (wave q) a =
      ∑ x, ∑ y, Real.cos (wave q y - wave q x) * (rod (vRoll a x) * rod (vRoll a y)) := by
    rw [amp,run,run,sq,sq,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [Real.cos_sub]; ring
  have hh (x : Coord n) :
      ∑ y, Real.cos (wave q y - wave q x) *
        avg c n p k (fun a => rod (vRoll a x) * rod (vRoll a y)) =
      ∑ z, cs q z.val * avg c n p k (fun a => rod (vRoll a 0) * rod (vRoll a z)) := by
    symm
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => ?_
    simp only [Equiv.coe_addLeft,on_cycle hq,rod_shift]
  rw [funext he]
  simp only [avg_sum,avg_mul,hh,sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul,rows]
  rw [mul_assoc,mul_div_cancel_left₀ _ (side_pos _).ne',Finset.sum_mul]
  exact sum_congr rfl fun z _ => by ring

theorem series (hc : 0 ≤ c) (hq : allowed n q) (p : ℕ) :
    pol c n p q = ∑ x : Coord n, cs q x.val * marginal c p x := by
  have ht := ((amp_limit hc (wave (n:=n) q) p).mul_const (side p : ℝ)).div_const (side n:ℝ)
  simp_rw [expand hq] at ht
  exact tendsto_nhds_unique ht (tendsto_finsetSum _ fun x _ => (rows_limit hc p x).const_mul _)

theorem square (c : ℝ) (n : ℕ) (q : ℝ) : pol c n n q = transverse c n q := by
  rw [pol,mul_div_cancel_right₀ _ (side_pos _).ne']; rfl

theorem bound (hc : 0 ≤ c) (n p : ℕ) (q : ℝ) : pol c n p q ≤ c := by
  have he := add_le_add (run_bound hc (fun x : Coord n => Real.cos (wave q x)) p)
    (run_bound hc (fun x : Coord n => Real.sin (wave q x)) p)
  rw [← mul_add,← add_div,← sum_add_distrib] at he
  simp only [Real.cos_sq_add_sin_sq,sum_const,nsmul_eq_mul,mul_one,card_univ,Coord,ZMod.card] at he
  rw [pol,div_le_iff₀ (side_pos _)]
  refine (mul_le_mul_of_nonneg_right he (side_pos p).le).trans_eq ?_
  rw [mul_assoc,div_mul_cancel₀ _ (side_pos _).ne']

end Wave

end Clock
end Half
