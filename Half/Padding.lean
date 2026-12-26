module

public import Half.Schatten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A measured strip with an unused half-width at each end. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Form

open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {A B T : Mat I ℝ}
  {x y s t r c d : ℝ} {u v w z : I → ℝ} {m n : ℕ}

variable {L Q D : Mat I ℝ}


omit [DecidableEq I] in
theorem Bdd.pad (h : Bdd A c) (hc : 0 < c) (hb : Bdd B 1) :
    Bdd (B*A*B) c := by
  simpa only [one_mul,mul_one] using
    (hb.prod h zero_lt_one hc).prod hb (by simpa using hc) zero_lt_one

omit [DecidableEq I] in
theorem Profile.pad (h : Profile T L Q) (hB : B.IsSymm) (hb : Bdd B 1) :
    Profile (B*T*B) (B*L*B) (B*Q*B) := by
  refine ⟨?_,h.short.pad zero_lt_one hb,?_,?_,h.linear.pad (by norm_num) hb,h.quad.pad (by norm_num) hb⟩
  · simpa only [Polar.sandwich,hB.eq] using h.start.sand B
  · simp only [transpose_mul,hB.eq,h.skew,Matrix.mul_assoc,neg_mul,mul_neg]
  simp only [transpose_mul,hB.eq,h.symm,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem Taylor.pad (h : Taylor A T L Q x) (hx : 0 < x) (hb : Bdd B 1) :
    Taylor (B*A*B) (B*T*B) (B*L*B) (B*Q*B) x := by
  simpa only [Taylor,mul_sub,sub_mul,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul]
    using (Bdd.pad h (by positivity) hb)

theorem padded (hp : Profile T L Q) (ht : Taylor A T L Q x) (hx : 0 < x) (hs : Small x)
    (hB : B.IsSymm) (hb : Bdd B 1) (he : T = B^2) (n : ℕ) :
    moment (B*A*B) (2*n) ≤ 40 * Real.exp (10^11*x^2)^(4*n) * (B^(16*n)).trace +
      (3/4:ℝ)^n * (B^(2*n)).trace := by
  have hg : B*T*B = B^4 := by rw [he,← pow_succ',← pow_succ]
  have hh : Bdd (A*B) (3/2) := by
    simpa using ((hp.first ht hx hs).mono (close hs hx.le)).prod hb (by norm_num) zero_lt_one
  have ha (u : I → ℝ) := length_base hh (by norm_num) B u
  simp only [← Matrix.mul_assoc,hB.eq] at ha
  have hu := left B
  rw [hB.eq] at hu
  have hv := schatten (hp.pad hB hb) (ht.pad hx hb) hx hs hu ha n
  rwa [hg,← pow_mul,← sq,← pow_mul,show 4*(4*n) = 16*n by omega] at hv

theorem moment_scale (A : Mat I ℝ) (x : ℝ) (m : ℕ) :
    moment (x • A) m = x^(2*m) * moment A m := by
  simp only [moment,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_pow,
    trace_smul,smul_eq_mul,pow_mul,sq]

theorem moment_symm (h : A.IsSymm) (n : ℕ) : moment A n = (A^(2*n)).trace := by
  rw [moment,h.eq,← sq,pow_mul]

end Form
end Half
