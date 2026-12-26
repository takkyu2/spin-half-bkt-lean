module

public import Half.Variance
public import Half.Kinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separated translates of a fixed pair on a torus of side 4 k². -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

variable {k n : ℕ} {d : Lattice} {c : ℝ}

def sampleSide (k : ℕ) := 4*k*k-4
def centerAt (i : Fin k) : Lattice := (2*k*i.val,0)
def shiftAt (i : Fin k) (d : Lattice) : Lattice := (2*k*i.val+d.1,d.2)
def probes (d : Lattice) (i : Fin k) : Pattern := [centerAt i,shiftAt i d]
def scalar (n : ℕ) (c : ℝ) (d : Lattice) := equalCorr 0 c 0 (atRect n n d)

theorem size_sample (hk : 0 < k) : side (sampleSide k) = 4*k*k := by
  unfold side sampleSide
  have := Nat.mul_le_mul (show 4*1 ≤ 4*k by omega) hk
  omega

theorem fit_point (i : Fin k) {a : ℕ} (ha : a < k) :
    2*k*i.val + a < 2*k*k := by
  have ht := Nat.mul_le_mul_left (2*k) (show i.val+1 ≤ k from i.isLt)
  rw [Nat.mul_succ] at ht
  omega

theorem probes_fit (hd : d.1 < k) (hd' : d.2 < k) (a : ℝ) :
    (sampleMean (probes (k := k) d) a).within (2*k*k) ∧
    (sampleMean (probes (k := k) d) a).trans.within (2*k*k) := by
  have hk := Nat.mul_le_mul_right k (by omega : 1 ≤ 2*k)
  constructor <;> rintro (_|i) z hz <;>
    simp [Test.trans,sampleMean,probes,turnWord] at hz
  all_goals rcases hz with rfl|rfl <;> simp only [centerAt,shiftAt,Prod.swap_prod_mk] <;>
    have := fit_point i hd <;> omega

theorem probe_value (i : Fin k) (d : Lattice) (c : ℝ) (n : ℕ) :
    expect c (mat n n (probes d i)) = scalar n c d := by
  simp only [mat,probes,List.map_cons,List.map_nil,xword,mul_one]
  rw [expect_pair,equal_difference,scalar]
  congr 1
  ext <;> simp [atRect,centerAt,shiftAt]

theorem nat_gap {a b : ℕ} (ha : a < k) (_hb : b < k) (i j : Fin k) (h : i < j) :
    k ≤ (2*k*j.val + b) - (2*k*i.val+a) := by
  have ht := Nat.mul_le_mul_left (2*k) (show i.val+1 ≤ j.val from h)
  rw [Nat.mul_succ] at ht
  omega

theorem distance_gap (hk : 0 < k) {a b : ℕ} (ha : a < k) (hb : b < k)
    {i j : Fin k} (h : i < j) (y z : ℕ) :
    let n := sampleSide k
    k ≤ R (atRect n n (2*k*j.val+b,z) - atRect n n (2*k*i.val+a,y)) := by
  let t := 2*k*j.val+b - (2*k*i.val+a)
  have ht : k ≤ t := nat_gap ha hb i j h
  have hu := fit_point j hb
  have hv : 2*t ≤ side (sampleSide k) := by
    rw [size_sample hk,show 4*k*k = 2*(2*k*k) by ring]
    unfold t
    omega
  apply le_max_of_le_left
  change k ≤ rad (n := sampleSide k) (↑(2*k*j.val+b:ℕ) - (↑(2*k*i.val+a:ℕ) : Coord (sampleSide k)))
  rw [← Nat.cast_sub (by unfold t at ht; omega),rad,ZMod.val_natCast_of_lt (by
    unfold t at ht hv; omega)]
  exact le_min ht (by unfold t at ht hv; omega)

theorem different {x y : Site n} (hk : 0 < k) (h : k ≤ R (y-x)) : x ≠ y := by
  rintro rfl
  rw [sub_self,R_zero] at h
  omega

theorem distinct_probe (i : Fin k) (hd : d.1 < k) (hd' : d.2 < k) (hne : d ≠ 0) :
    atRect (sampleSide k) (sampleSide k) (centerAt i) ≠
      atRect (sampleSide k) (sampleSide k) (shiftAt i d) := by
  let n := sampleSide k
  have hk : 0 < k := by omega
  have ht : k ≤ 2*k*k := by nlinarith [Nat.mul_le_mul_right k (show 1 ≤ 2*k by omega)]
  have hs : 2*k*k < side n := by unfold n; rw [size_sample hk]; nlinarith
  intro h
  have h₁ : ((2*k*i.val:ℕ):Coord n) = ↑(2*k*i.val+d.1:ℕ) := congrArg Prod.fst h
  have h₂ : ((0:ℕ):Coord n) = (d.2:Coord n) := congrArg Prod.snd h
  have hx := congrArg ZMod.val h₁
  have hy := congrArg ZMod.val h₂
  have hf := fit_point i hd
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hx hy
  exact hne (Prod.ext (by change d.1 = 0; omega) (by change d.2 = 0; omega))

def tailBound (c : ℝ) (k : ℕ) := 2 * (k:ℝ) ^ (-exponent 0 1 c)

theorem small_pair (hc : 0 ≤ c) (hk : 0 < k) {x y : Site n} (h : k ≤ R (y-x)) :
    equalCorr 0 c x y ≤ tailBound c k := by
  have ht := power_upper (show (0:ℝ) ≤ 1 by norm_num) hc 0 (y-x)
  have he := G_equal 0 1 c (y-x)
  rw [mul_one] at he
  rw [equal_difference,he,tailBound]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine ht.trans ?_
  rw [show cap 0 = 1 by norm_num [cap,spin],one_pow,one_mul]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [show (k:ℝ) ≤ R (y-x) by exact_mod_cast h])
    (neg_nonpos.mpr (exponent_pos zero_le_one hc _).le)

end Half
