module

public import Half.Web
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer conservation, real and imaginary fugacities. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

def tick : Mark → ℤ
  | none => 0
  | some b => signStep b

def flux (s : Ink k) : ℤ := ∑ i, tick (s i)

def linear (f : Edge n p → ℝ) (a : Web n p k) := ∑ e, f e * flux (a e)

theorem flux_neg (s : Ink k) : flux (invert s) = -flux s := by
  rw [flux,flux,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold invert
  cases s i <;> simp [turn,tick,signStep_not]

def charge (i : Digit 0) : ℤ := i.val

theorem gate_charge (w e s t : Mark) :
    Carries charge (gate w e s t) (tick w - tick e + (tick s - tick t)) := by
  have h (b : Bool) : Carries charge (ladder b) (signStep b) := by
    intro i j hij
    unfold charge
    cases b
    · have := ladderC_ne (i := i) (j := j) hij
      simp [signStep]; omega
    have := ladderC_ne (i := j) (j := i) hij
    simp [signStep]; omega
  have hr (b : Bool) : Carries charge (ladder (!b)) (-signStep b) := by
    rw [← signStep_not]; exact h _
  cases w <;> cases e <;> cases s <;> cases t <;> simp [gate,tick] <;>
    first | exact Carries.one _ | exact Carries.zero _ _ | exact h _ | exact hr _

theorem balanced (w e s t : Ink k) (h : site w e s t ≠ 0) :
    flux w - flux e + (flux s - flux t) = 0 := by
  have hn : (spool w e s t).trace ≠ 0 := fun he => h (by rw [site,he]; rfl)
  simpa only [flux,sum_add_distrib,sum_sub_distrib] using
    Carries.closed (Carries.ofFn fun i => gate_charge (w i) (e i) (s i) (t i)) hn

theorem conserve {a : Web n p k} (h : weight c a ≠ 0) (x : Coord n) (y : Coord p) :
    flux (a ((x-1,y),false)) - flux (a ((x,y),false)) +
      (flux (a ((x,y-1),true)) - flux (a ((x,y),true))) = 0 := by
  apply balanced
  intro he
  apply h
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (x,y)) (show vertex a (x,y) = 0 from he))

theorem column {a : Web n p k} (h : weight c a ≠ 0) (y : Coord p) :
    ∑ x : Coord n, flux (a ((x,y-1),true)) = ∑ x : Coord n, flux (a ((x,y),true)) := by
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => conserve h x y)
  have eq : ∑ x : Coord n, flux (a ((x-1,y),false)) = ∑ x : Coord n, flux (a ((x,y),false)) :=
    Equiv.sum_comp (Equiv.subRight 1) (fun x => flux (a ((x,y),false)))
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,eq,sub_self,zero_add,sum_const_zero] at hh
  exact sub_eq_zero.mp hh

theorem marked_cis (f : Edge n p → ℝ) (a : Web n p k) :
    marked (tag f) a = cis (linear f a) := by
  unfold marked linear cis
  rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [flux,Int.cast_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  cases a e i with
  | none => simp [stamp,tick]
  | some b => cases b <;> simp [stamp,tag,tick,signStep,spinPhase,cis]

def tilted {E : Type} (f : E → ℝ) : Tags E := fun a => Real.exp (f a.1 * signStep a.2)

theorem marked_tilt (f : Edge n p → ℝ) (a : Web n p k) :
    marked (tilted f) a = Real.exp (linear f a) := by
  unfold marked linear
  rw [Real.exp_sum,Complex.ofReal_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [flux,Int.cast_sum,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  cases a e i <;> simp [stamp,tick,tilted]

def total (c : ℝ) (n p k : ℕ) (F : Web n p k → ℝ) := ∑ a, weight c a * F a

theorem cosine (c : ℝ) (f : Edge n p → ℝ) :
    Tendsto (fun k => total c n p k fun a => Real.cos (linear f a)) atTop
      (𝓝 (netZ 0 c (gridNet n p) (tag f))) := by
  simpa only [total,marked_cis,cis,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re] using quantum c (tag f)

theorem mgf (c : ℝ) (f : Edge n p → ℝ) :
    Tendsto (fun k => total c n p k fun a => Real.exp (linear f a)) atTop
      (𝓝 (netZ 0 c (gridNet n p) (tilted f))) := by
  simpa only [total,marked_tilt,← Complex.ofReal_mul,Complex.ofReal_re] using quantum c (tilted f)

theorem empty (c : ℝ) (n p : ℕ) :
    Tendsto (fun k => ∑ a : Web n p k, weight c a) atTop (𝓝 (freeZ 0 c n p)) := by
  simpa [total,linear,tag_zero,freeZ_eq] using cosine c (fun _ : Edge n p => 0)

end Clock
end Half
