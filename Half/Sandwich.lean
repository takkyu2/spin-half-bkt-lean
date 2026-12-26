module

public import Half.TwoBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-sided Hilbert-Schmidt interpolation, including signed and zero eigenvalues. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix

variable {I : Type} [Fintype I] {T A : Mat I ℝ}

def size2 (A : Mat I ℝ) := (A*Aᵀ).trace

theorem dot (A B : Mat I ℝ) :
    (A * Bᵀ).trace = ∑ x : I × I, A x.1 x.2 * B x.1 x.2 := by
  simp only [Fintype.sum_prod_type,trace,diag_apply,Matrix.mul_apply,transpose_apply]

theorem size_sum (A : Mat I ℝ) : size2 A = ∑ x : I × I, A x.1 x.2 ^ 2 := by
  simp only [size2,dot,sq]

theorem size_nn (A : Mat I ℝ) : 0 ≤ size2 A := by
  rw [size_sum]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem cs (A B : Mat I ℝ) : (A*Bᵀ).trace ^ 2 ≤ size2 A * size2 B := by
  rw [dot,size_sum,size_sum]
  exact sum_mul_sq_le_sq_mul_sq ..

theorem cs' (A B : Mat I ℝ) : (A*B).trace ^ 2 ≤ size2 A * size2 B := by
  have h := cs A Bᵀ
  rw [transpose_transpose,size2,size2,transpose_transpose,trace_mul_comm Bᵀ] at h
  exact h

variable [DecidableEq I]

def window (T A : Mat I ℝ) (a b : ℕ) := T^b * A * T^a

def energy (T A : Mat I ℝ) (a b : ℕ) := size2 (window T A a b)

theorem window_dot (h : T.IsSymm) (A : Mat I ℝ) (a b d e : ℕ) :
    (window T A a b * (window T A d e)ᵀ).trace =
      (A * T^(a+d) * Aᵀ * T^(e+b)).trace := by
  simp only [window,transpose_mul,transpose_pow,h.eq,pow_add,Matrix.mul_assoc]
  rw [trace_mul_comm (T^b)]
  simp only [Matrix.mul_assoc]

theorem energy_eq (h : T.IsSymm) (A : Mat I ℝ) (a b : ℕ) :
    energy T A a b = (A * T^(2*a) * Aᵀ * T^(2*b)).trace := by
  rw [energy,size2,window_dot h,two_mul,two_mul]

theorem energy_skew (h : T.IsSymm) (ha : Aᵀ = -A) (a b : ℕ) :
    energy T A a b = -(A * T^(2*a) * A * T^(2*b)).trace := by
  rw [energy_eq h,ha,mul_neg,neg_mul,trace_neg]

theorem middle (h : T.IsSymm) (A : Mat I ℝ) {a b d e i j : ℕ}
    (hi : a+d = 2*i) (hj : e+b = 2*j) :
    energy T A i j ^ 2 ≤ energy T A a b * energy T A d e := by
  have hs := cs (window T A a b) (window T A d e)
  rw [window_dot h,hi,hj,← energy_eq h] at hs
  exact hs

theorem doubling (h : T.IsSymm) (A : Mat I ℝ) (i : ℕ) :
    energy T A i i ^ 2 ≤ energy T A 0 0 * energy T A (2*i) (2*i) :=
  middle h A (zero_add _) (add_zero _)

variable {b d l s g j : ℕ}

def H (p k : ℕ) (c : ℝ) (l g d : ℕ) := energy (bare p k c) (front p k c l) g d

theorem H_nn (p k : ℕ) (c : ℝ) (l g d : ℕ) : 0 ≤ H p k c l g d := size_nn _

theorem H_eq (hc : 0 ≤ c) (h : side n = 2*l+2*g+2*d) (p k : ℕ) :
    H p k c l g d = -total c n p k (fun a => band 0 l a * band (l+2*g) l a) := by
  rw [H,energy_skew (bare_symm ..) (front_skew ..),cross_band hc (by omega) (by omega),
    show l+2*g-(0+l) = 2*g by omega,show side n-(l+2*g+l)+0 = 2*d by omega]

theorem band_neg (hc : 0 ≤ c) (b d l : ℕ) (hn : Even (side n)) (hl : Even l)
    (hb : 2*b + l ≤ 2*d) (hd : 2*d+l ≤ side n) (p k : ℕ) :
    avg c n p k (fun a => band (2*b) l a * band (2*d) l a) ≤ 0 := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨r,hr⟩ := hl
  rw [avg_def]
  apply div_nonpos_of_nonpos_of_nonneg _ (freeZ_pos ..).le
  rw [cross_band hc hb hd,show 2*d-(2*b+l) = 2*(d-(b+r)) by omega,
    show side n-(2*d+l)+2*b = 2*(m-(d+r)+b) by omega]
  exact neg_nonneg.mp ((H_nn p k c l (d-(b+r)) (m-(d+r)+b)).trans_eq
    (energy_skew (bare_symm ..) (front_skew ..) _ _))

theorem size_block (hc : 0 ≤ c) {F : List (Ribbon p k) → ℝ}
    (h : ∀ w, |F w| ≤ 1) (s : ℕ) :
    size2 (block s c F) ≤ (bare p k c ^ (2*s)).trace := by
  have he : size2 (bare p k c ^ s) = (bare p k c ^ (2*s)).trace := by
    rw [size2,transpose_pow,(bare_symm ..).eq,← pow_add,two_mul]
  rw [← he,size_sum,size_sum]
  exact sum_le_sum fun x _ => sq_le_sq.mpr ((block_abs hc h s _ _).trans (le_abs_self _))

end Clock
end Half
