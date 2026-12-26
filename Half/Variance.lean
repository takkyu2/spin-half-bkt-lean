module

public import Half.Lebowitz
public import Half.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Mean and variance of a translated X-pair, without assuming a limiting state. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace

variable {n p k : ℕ} {a c α : ℝ}

def expect (c : ℝ) (A : SpinMat 0 (Site n)) := obs c (gridNet n n) A / part 0 n c

theorem expect_one (c : ℝ) (n : ℕ) : expect (n := n) c 1 = 1 := by
  rw [expect,obs,mul_one]
  change totalZ c (gridNet n n) / _ = _
  rw [square_total,div_self (part_pos ..).ne']

theorem expect_smul (c a : ℝ) (A : SpinMat 0 (Site n)) :
    expect c ((a:ℂ) • A) = a * expect c A := by
  rw [expect,expect,obs,obs,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,mul_div_assoc]

theorem expect_sub (c : ℝ) (A B : SpinMat 0 (Site n)) :
    expect c (A-B) = expect c A - expect c B := by
  rw [expect,expect,expect,obs,obs,obs,mul_sub,trace_sub,Complex.sub_re,sub_div]

theorem expect_sum {I : Type} [Fintype I] (c : ℝ) (T : I → SpinMat 0 (Site n)) :
    expect c (∑ i, T i) = ∑ i, expect c (T i) := by
  simp only [expect,obs,Finset.mul_sum,trace_sum,Complex.re_sum,Finset.sum_div]

theorem test_expect {I : Type} [Fintype I] (F : Test I) (c : ℝ) (n : ℕ) :
    F.mean c n n = expect c (F.value n n) := by
  rw [Test.mean,expect,← square_total,freeZ_eq]
  rfl

theorem expect_pair (c : ℝ) (x y : Site n) :
    expect c (px x * px y) = equalCorr 0 c x y := by
  rw [expect,pair_trace_eq,mul_div_cancel_right₀ _ (part_pos ..).ne']

theorem equal_one (c : ℝ) (x : Site n) : equalCorr 0 c x x = 1 := by
  rw [← expect_pair,px_twice,expect_one]

theorem equal_le_one (c : ℝ) (x y : Site n) : equalCorr 0 c x y ≤ 1 := by
  have ht := thermal_sq (boxGen_star 0 c n n) (px x-px y)
  rw [conjTranspose_sub,px_star,px_star] at ht
  have hu : 0 ≤ expect c ((px x-px y)*(px x-px y)) := div_nonneg ht (part_pos ..).le
  rw [sub_mul,mul_sub,mul_sub,expect_sub,expect_sub,expect_sub,
    px_twice,px_twice,px_comm y x,expect_one,expect_pair] at hu
  linarith only [hu]

def sampleMean (W : Fin k → Pattern) (a : ℝ) : Test (Option (Fin k)) where
  coef i := i.elim (-a) (fun _ => (k:ℝ)⁻¹)
  term i := i.elim [] W

theorem sample_norm (W : Fin k → Pattern) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : 0 < k) :
    ∑ i, |(sampleMean W a).coef i| ≤ 2 := by
  rw [Fintype.sum_option]
  simp only [sampleMean,Option.elim_none,Option.elim_some,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,abs_neg,abs_of_nonneg ha,abs_inv,abs_of_nonneg (show 0 ≤ (k:ℝ) from Nat.cast_nonneg k),
    mul_inv_cancel₀ (by positivity : (k:ℝ) ≠ 0)]
  linarith

theorem sample_value (n p : ℕ) (W : Fin k → Pattern) (a : ℝ) :
    (sampleMean W a).value n p =
      (((k:ℝ)⁻¹:ℝ):ℂ) • (∑ i, mat n p (W i)) - (a:ℂ) • 1 := by
  rw [Test.value,Fintype.sum_option]
  simp only [sampleMean,Option.elim_none,Option.elim_some,Complex.ofReal_neg,neg_smul,
    ← Finset.smul_sum,sub_eq_add_neg,add_comm]
  rfl

theorem sample_center (W : Fin k → Pattern) (a c d : ℝ) (hk : 0 < k)
    (h : ∀ i, expect (n := n) c (mat n n (W i)) = d) :
    (sampleMean W a).mean c n n = d-a := by
  rw [test_expect,sample_value,expect_sub,expect_smul,expect_smul,expect_one,expect_sum]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [inv_mul_cancel_left₀ (by positivity)]

theorem variance_sum (T : Fin k → Fin k → ℝ) (hk : 0 < k)
    (hd : ∀ i, T i i ≤ 1) (ho : ∀ i j, i ≠ j → T i j ≤ α) (hp : 0 ≤ α) :
    (k:ℝ)⁻¹ * ((k:ℝ)⁻¹ * (∑ i, ∑ j, T i j)) ≤ (k:ℝ)⁻¹ + α := by
  have ht : ∑ i, ∑ j, T i j ≤ ∑ i : Fin k, ∑ j : Fin k, ((if i=j then 1 else 0:ℝ)+α) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · next h => subst j; exact (hd i).trans (le_add_of_nonneg_right hp)
    · next h => rw [zero_add]; exact ho _ _ h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity)) (by positivity)).trans ?_
  simp [sum_add_distrib]
  field_simp
  linarith


theorem sample_variance (W : Fin k → Pattern) (hk : 0 < k)
    (h : ∀ i, expect c (mat n n (W i)) = a) (hp : 0 ≤ α)
    (ho : ∀ i j, i ≠ j → expect c (mat n n (W i) * mat n n (W j)) ≤ a^2 + α) :
    (sampleMean W a).sqr.mean c n n ≤ (k:ℝ)⁻¹ + α := by
  let B i := mat n n (W i) - (a:ℂ) • 1
  have ht (i j : Fin k) :
      expect c (B i * B j) = expect c (mat n n (W i) * mat n n (W j)) - a^2 := by
    unfold B
    rw [sub_mul,mul_sub,mul_sub,Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul,
      Matrix.smul_mul,one_mul,expect_sub,expect_sub,expect_sub,expect_smul,expect_smul,
      expect_smul,expect_smul,expect_one,h i,h j]
    ring
  have he : (sampleMean W a).value n n = (((k:ℝ)⁻¹:ℝ):ℂ) • ∑ i, B i := by
    rw [sample_value]
    unfold B
    rw [sum_sub_distrib,smul_sub,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,Complex.ofReal_inv,Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k:ℂ) ≠ 0),one_smul]
  rw [test_expect,Test.value_sqr,he,Matrix.smul_mul,Matrix.mul_smul,expect_smul,
    expect_smul,Finset.sum_mul,expect_sum]
  have hw (i : Fin k) : expect c (B i * ∑ j, B j) = ∑ j, expect c (B i * B j) := by
    rw [Finset.mul_sum,expect_sum]
  simp only [hw]
  refine variance_sum (fun i j => expect c (B i*B j)) hk ?_ ?_ hp
  · intro i
    rw [ht,mat,xword_twice,expect_one]
    exact sub_le_self _ (sq_nonneg _)
  intro i j hij
  rw [ht]
  linarith only [ho i j hij]

end Half
