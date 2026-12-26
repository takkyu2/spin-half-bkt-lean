module

public import Half.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonnegative real symmetric transfer with an odd signed column current. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix

abbrev Ribbon (p k : ℕ) := Coord p → Ink k
abbrev Rolls (n p k : ℕ) := Coord n → Ribbon p k
abbrev TM (p k : ℕ) := Mat (Ribbon p k) ℝ

def hRoll (a : Web n p k) : Rolls n p k := fun x y => a ((x,y),false)
def vRoll (a : Web n p k) : Rolls n p k := fun x y => a ((x,y),true)

def rollEquiv (n p k : ℕ) : Web n p k ≃ Rolls n p k × Rolls n p k where
  toFun a := (hRoll a, vRoll a)
  invFun z e := if e.2 then z.2 e.1.1 e.1.2 else z.1 e.1.1 e.1.2
  left_inv a := by funext e; rcases e with ⟨⟨_,_⟩,_|_⟩ <;> rfl
  right_inv z := rfl

def rev (p k : ℕ) : Equiv.Perm (Ribbon p k) where
  toFun v y := invert (v y)
  invFun v y := invert (v y)
  left_inv v := by funext y; exact invert_invert _
  right_inv v := by funext y; exact invert_invert _

def bill (c : ℝ) (s : Ribbon p k) := ∏ y, price c (s y)

def unit (c : ℝ) (s t v : Ribbon p k) :=
  Real.sqrt (bill c s) * Real.sqrt (bill c t) * bill c v *
    ∏ y, site (s y) (t y) (v (y-1)) (v y)

theorem bill_nn (hc : 0 ≤ c) (s : Ribbon p k) : 0 ≤ bill c s :=
  prod_nonneg fun _ _ => price_nn hc _

theorem unit_nn (hc : 0 ≤ c) (s t v : Ribbon p k) : 0 ≤ unit c s t v :=
  mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (bill_nn hc _)) (prod_nonneg fun _ _ => (spool_nn ..).re)

theorem bill_rev (c : ℝ) (v : Ribbon p k) : bill c (rev p k v) = bill c v := by
  refine prod_congr rfl fun y _ => prod_congr rfl fun i _ => ?_
  change cost _ _ (turn (v y i)) = _
  cases v y i <;> rfl

theorem unit_rev (c : ℝ) (s t v : Ribbon p k) :
    unit c s t v = unit c t s (rev p k v) := by
  rw [unit,unit,bill_rev,mul_comm (Real.sqrt (bill c t))]
  congr 1
  exact prod_congr rfl fun _ _ => site_symm ..

def transfer (c : ℝ) (F : Ribbon p k → ℝ) : TM p k :=
  Matrix.of fun s t => ∑ v, unit c s t v * F v

def bare (p k : ℕ) (c : ℝ) : TM p k := transfer c (fun _ => 1)

theorem transfer_rev (c : ℝ) (F : Ribbon p k → ℝ) :
    (transfer c F)ᵀ = transfer c (F ∘ rev p k) := by
  ext s t
  simp only [transpose_apply,transfer,Matrix.of_apply,Function.comp_apply]
  symm
  exact Fintype.sum_equiv (rev p k) _ _ fun v => by rw [unit_rev c s t v]

theorem bare_symm (p k : ℕ) (c : ℝ) : (bare p k c).IsSymm := transfer_rev c _

theorem bare_nn (hc : 0 ≤ c) (p k : ℕ) : PositiveEntries (bare p k c) :=
  fun _ _ => sum_nonneg fun _ _ => mul_nonneg (unit_nn hc _ _ _) zero_le_one

theorem weight_eq (hc : 0 ≤ c) (a : Web n p k) :
    weight c a = ∏ x, unit c (hRoll a (x-1)) (hRoll a x) (vRoll a x) := by
  simp only [unit,prod_mul_distrib]
  have he : ∏ x, Real.sqrt (bill c (hRoll a (x-1))) =
      ∏ x, Real.sqrt (bill c (hRoll a x)) :=
    Equiv.prod_comp (Equiv.subRight 1) (fun x => Real.sqrt (bill c (hRoll a x)))
  rw [he,← prod_mul_distrib]
  simp_rw [Real.mul_self_sqrt (bill_nn hc _)]
  unfold weight
  congr 1
  · rw [Fintype.prod_prod_type_right,Fintype.prod_bool,mul_comm]
    simp only [bill,hRoll,vRoll,Fintype.prod_prod_type]
  rw [Fintype.prod_prod_type]
  rfl

theorem factor (hc : 0 ≤ c) (F : Coord n → Ribbon p k → ℝ)
    (G : Coord n → Ribbon p k → ℝ) :
    total c n p k (fun a => ∏ x, F x (vRoll a x) * G x (hRoll a x)) =
      (cycleProd (fun x => Matrix.of fun s t => transfer c (F x) s t * G x t)).trace := by
  rw [total,cycle_trace,← Equiv.sum_comp (rollEquiv n p k).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp only [Matrix.of_apply,transfer,Finset.sum_mul]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [weight_eq hc,← prod_mul_distrib]
  exact prod_congr rfl fun x _ => (mul_assoc _ _ _).symm

theorem inserted (hc : 0 ≤ c) (F : Coord n → Ribbon p k → ℝ) :
    total c n p k (fun a => ∏ x, F x (vRoll a x)) =
      (cycleProd (fun x => transfer c (F x))).trace := by
  simpa only [mul_one,Matrix.of_apply] using!
    factor hc F (fun _ _ => 1)

theorem trace_bare (hc : 0 ≤ c) (n p k : ℕ) :
    (bare p k c ^ side n).trace = ∑ a : Web n p k, weight c a := by
  simpa only [total,prod_const_one,mul_one,cycle_const,bare] using!
    (inserted (n := n) (p := p) (k := k) hc (fun _ _ => 1)).symm

end Clock
end Half
