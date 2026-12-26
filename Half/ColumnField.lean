module

public import Half.Ribbon
public import Half.RealTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Vertical currents in microscopic units and transverse probes. The whole flux is an integer. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

def rod (v : Ribbon p k) := (∑ y, (flux (v y) : ℝ)) / side p

def run (f : Coord n → ℝ) (a : Web n p k) := ∑ x, f x * rod (vRoll a x)

def field (p : ℕ) (f : Coord n → ℝ) (e : Edge n p) := if e.2 then f e.1.1 / side p else 0

def winding (a : Web n p k) := ∑ x, rod (vRoll a x)

theorem rod_rev (v : Ribbon p k) : rod (rev p k v) = -rod v := by
  change (∑ y, (flux (invert (v y)) : ℝ)) / side p = _
  simp [flux_neg,rod,neg_div]

theorem field_run (f : Coord n → ℝ) (a : Web n p k) : linear (field p f) a = run f a := by
  rw [linear,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool,field,Bool.false_eq_true,ite_false,ite_true,zero_mul,add_zero,
    rod,vRoll,← Finset.mul_sum]
  ring

theorem field_cost (f : Coord n → ℝ) (p : ℕ) :
    (∑ e, field p f e ^ 2) = (∑ x, f x ^ 2) / side p := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool,field,Bool.false_eq_true,ite_false,ite_true,show (0:ℝ)^2 = 0 by norm_num,
    add_zero,sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul]
  have h := side_pos p
  field_simp

theorem run_second (hc : 0 ≤ c) (f : Coord n → ℝ) (p : ℕ) :
    Tendsto (fun k => avg c n p k fun a => run f a ^ 2) atTop (𝓝 (response c (field p f))) := by
  simpa only [field_run] using second hc (field p f)

theorem run_bound (hc : 0 ≤ c) (f : Coord n → ℝ) (p : ℕ) :
    response c (field p f) ≤ c * ((∑ x, f x ^ 2) / side p) := by
  simpa only [field_cost] using bound hc (field p f)

theorem constant_field (hc : 0 ≤ c) (n : ℕ) (i : Bool) :
    response c (field n (fun _ : Coord n => 1)) = U 0 n 1 c i := by
  rw [← full hc]
  have he : loss c (field n (fun _ : Coord n => 1)) =
      loss c (fun e : Edge n n => distributed 1 e) := by
    funext t
    unfold loss
    congr 2
    apply netZ_rename _ _ (Equiv.prodComm _ _) (swapEdge n n)
    · rintro ⟨⟨x,y⟩,b⟩ r
      cases b <;> cases r <;> rfl
    rintro ⟨⟨x,y⟩,b⟩ r
    cases b <;> simp [tag,field,distributed,swapEdge]
  rw [response,response,he]

theorem wind_limit (hc : 0 ≤ c) (n : ℕ) (i : Bool) :
    Tendsto (fun k => avg c n n k fun a => winding a ^ 2) atTop (𝓝 (U 0 n 1 c i)) := by
  rw [← constant_field hc]
  simpa only [run,one_mul,winding] using run_second hc (fun _ : Coord n => 1) n

theorem wind_int {a : Web n p k} (h : weight c a ≠ 0) :
    ∃ z : ℤ, winding a = z := by
  let g (y : Coord p) : ℤ := ∑ x, flux (a ((x,y),true))
  have he (l : ℕ) : g l = g 0 := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hz : g ((↑(l+1 : ℕ) : Coord p)-1) = g (l+1 : ℕ) := column h _
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hz
      simpa only [Nat.cast_add,Nat.cast_one] using hz.symm.trans ih
  have ht (y : Coord p) : ∑ x, (flux (a ((x,y),true)) : ℝ) = (g 0 : ℝ) := by
    have hh : g y = g 0 := by simpa using he y.val
    exact_mod_cast hh
  refine ⟨g 0,?_⟩
  simp only [winding,rod,vRoll,← Finset.sum_div]
  rw [sum_comm]
  simp only [ht,sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (side_pos _).ne'

end Clock
end Half
