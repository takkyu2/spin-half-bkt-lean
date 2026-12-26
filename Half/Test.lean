module

public import Half.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite real linear combinations of local words, indexed explicitly for squaring. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix

structure Test (I : Type) where
  coef : I → ℝ
  term : I → Pattern

namespace Test
variable {I : Type} [Fintype I] (F : Test I) {n p r : ℕ} {c : ℝ}

def value (n p : ℕ) : SpinMat 0 (Rect n p) :=
  ∑ i, (F.coef i:ℂ) • mat n p (F.term i)

def trans : Test I := ⟨F.coef,fun i => turnWord (F.term i)⟩

def sqr : Test (I × I) :=
  ⟨fun a => F.coef a.1 * F.coef a.2,fun a => F.term a.1 ++ F.term a.2⟩

def within (r : ℕ) := ∀ i, Fits r (F.term i)

def cut (p r k : ℕ) (c : ℝ) :=
  ∑ i, (F.coef i:ℂ) • kernel p r k c (F.term i)

theorem star_value (n p : ℕ) : (F.value n p)ᴴ = F.value n p := by
  simp only [value,mat,conjTranspose_sum,conjTranspose_smul,xword_star,Complex.star_def,
    Complex.conj_ofReal]

theorem value_sqr (n p : ℕ) :
    F.sqr.value n p = F.value n p * F.value n p := by
  simp only [value,sqr,Fintype.sum_prod_type,Complex.ofReal_mul,mat_mul,Finset.sum_mul,
    Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mat,mat,xword_comm]

omit [Fintype I] in
theorem sqr_fits (h : F.within r) : F.sqr.within r := by
  rintro ⟨i,j⟩ z hz
  exact (List.mem_append.mp hz).elim (h i z) (h j z)

theorem transpose (n p : ℕ) :
    renameMat (renameSites (Digit 0) (Equiv.prodComm (Coord n) (Coord p))) (F.value n p) =
      F.trans.value p n := by
  simp only [value,map_sum,map_smul,mat_swap,trans]

def mean (c : ℝ) (n p : ℕ) := obs c (gridNet n p) (F.value n p) / freeZ 0 c n p

theorem mean_trans (c : ℝ) (n p : ℕ) : F.mean c n p = F.trans.mean c p n := by
  have he : Match (Equiv.prodComm (Coord n) (Coord p)) (gridNet n p) (gridNet p n) := by
    refine ⟨swapEdge n p,?_⟩
    rintro ⟨⟨x,y⟩,_|_⟩ <;> left <;> exact ⟨rfl,rfl⟩
  rw [mean,mean,he.observe c,transpose,freeZ_swap]

theorem mean_nonneg (c : ℝ) (n p : ℕ) : 0 ≤ F.sqr.mean c n p := by
  rw [mean,value_sqr]
  apply div_nonneg _ (freeZ_pos ..).le
  have h := thermal_sq (boxGen_star 0 c n p) (F.value n p)
  rw [star_value] at h
  exact h

theorem mean_eq (c : ℝ) (n p : ℕ) :
    F.mean c n p * freeZ 0 c n p = obs c (gridNet n p) (F.value n p) :=
  div_mul_cancel₀ _ (freeZ_pos ..).ne'

theorem cut_limit (hc : 0 ≤ c) (hr : r ≤ side n) (h : F.within r) (p : ℕ) :
    Tendsto (fun k => (F.cut p r k c * TM 0 p k c 0 ^ (side n-r)).trace.re)
      atTop (𝓝 (F.mean c n p * freeZ 0 c n p)) := by
  rw [F.mean_eq]
  have ht := tendsto_finsetSum univ (fun i _ => (kernel_limit hc hr (h i) p).const_mul (F.coef i))
  simpa only [cut,value,obs,Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.re_sum,
    Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using ht

theorem hs_limit (hc : 0 ≤ c) (hr : side n = 2*r) (h : F.within r) (p : ℕ) :
    Tendsto (fun k => hs (F.cut p r k c)) atTop
      (𝓝 (obs c (gridNet n p) (F.value n p * reflectOp n p (F.value n p)))) := by
  have ht := tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ =>
    ((mirror_limit hc hr (h j) (h i) p).const_mul (F.coef j)).const_mul (F.coef i)))
  simp only [hs_trace,cut,value,obs,map_sum,map_smul,conjTranspose_sum,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,trace_sum,
    Complex.re_sum,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at ht ⊢
  exact ht

end Test
end Half
