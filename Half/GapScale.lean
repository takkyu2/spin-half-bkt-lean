module

public import Half.Relay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing an even macroscopic width on every sufficiently large even torus. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

theorem widths {P N : ℕ} (hp : 8 ≤ P) (hn : 24*P ≤ N) :
    ∃ l : ℕ, Even l ∧ 2 ≤ l ∧ 3*(P*l) ≤ N ∧ N ≤ 4*(P*l) := by
  let j := N/(8*P)
  refine ⟨2*(j+1),even_two_mul _,Nat.le_mul_of_pos_right _ (Nat.succ_pos j),?_,?_⟩
  · have hu : 8*P*j ≤ N := Nat.mul_div_le N (8*P)
    rw [show 3*(P*(2*(j+1))) = 6*(P*j)+6*P by ring]
    rw [mul_assoc] at hu
    omega
  have hu : N < 8*P*(j+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [show 4*(P*(2*(j+1))) = 8*P*(j+1) by ring]
  exact hu.le

def large (c r : ℝ) : Prop :=
  8 ≤ r ∧ c ≤ r ∧ 15360 * turnAngle^2 * Real.exp 1 ≤ r

theorem choose_scale (c : ℝ) : ∃ j : ℕ, large c ((2:ℝ)^j) := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt
    (max (max 8 c) (15360 * turnAngle^2 * Real.exp 1)) (by norm_num : (1:ℝ) < 2)
  exact ⟨j,by unfold large; rcases max_le_iff.mp h.le with ⟨h₁,h₂⟩
              exact ⟨(max_le_iff.mp h₁).1,(max_le_iff.mp h₁).2,h₂⟩⟩

def award (c r : ℝ) (m : ℕ) :=
  let B := reserve c (2*r^3)
  (boost B (signal r ^ 2 / B) m)^2 / B / B

theorem award_pos (hc : 0 ≤ c) {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < award c r m := by
  have hb := reserve_pos hc (2*r^3)
  exact div_pos (div_pos (pow_pos (boost_pos hb (div_pos (pow_pos (signal_pos hr) 2) hb) m) 2)
    hb) hb

theorem opposite (hc : 0 ≤ c) {r : ℝ} (hr : large c r)
    (m : ℕ) (hm : r^3 = ((2^m:ℕ):ℝ))
    (hn : Even (side n)) (hN : 24*2^m ≤ side n)
    (hu : 1/10 < U 0 n 1 c false) :
    award c r m ≤ mode c n n (stair (first n)) - U 0 n 1 c false := by
  let P := 2^m
  let R := 2*r^3
  let B := reserve c R
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr₁ : r ≤ r^3 := le_self_pow₀ (by linarith [hr.1]) (by decide)
  have hp : 8 ≤ P := by
    have hp : (8:ℝ) ≤ (P:ℝ) := hr.1.trans (hr₁.trans_eq hm)
    exact_mod_cast hp
  obtain ⟨l,hl,hl₂,h₁,h₂⟩ := widths hp hN
  have hlp : 8*l ≤ P*l := Nat.mul_le_mul_right _ hp
  let g := P*l
  let s := side n - 3*l
  have hs : 3*l+s = side n := by omega
  have hsize : (side n:ℝ) ≤ 4 * r^3 * l := by
    rw [hm,mul_assoc]
    exact_mod_cast h₂
  have hsize' : 3*(r^3*l) ≤ (side n:ℝ) := by
    rw [hm]; exact_mod_cast h₁
  have hR : 1 ≤ R := by unfold R; linarith [hr.1]
  have hprice : (side n:ℝ) ≤ R * (2*l) := by unfold R; linarith only [hsize]
  have hb := reserve_pos hc R
  have hlN : (l:ℝ) ≤ side n := by exact_mod_cast (show l ≤ side n by omega)
  have hz := ren_high hc (zero_le_one.trans hR) hl₂ hlN hprice
  have hpN : r ≤ side n := by
    apply hr₁.trans
    rw [hm]
    exact_mod_cast (show P ≤ side n by unfold P; omega)
  have ht : c * r^2 * (3*l) ≤ (side n:ℝ) := by
    linarith only [hsize',mul_le_mul_of_nonneg_right hr.2.1 (show 0 ≤ r^2*l by positivity)]
  have seed := ren_seed hc hs (by omega) hR (by omega) hr₀
    (sine_low hc hn hl hs hr₀ hpN ht hsize hr.2.2 hu)
  have hpos := div_pos (pow_pos (signal_pos hr₀) 2) hb
  have hw := boosted hc hb (hz 0 0) hpos seed m
  obtain ⟨j,hj⟩ := hn
  let d := j-l-g
  have he : side n = 2*l+2*g+2*d := by unfold d g; omega
  have hd : d ≤ g := by unfold d g; omega
  have hi := shift_out hc hb (boost_pos hb hpos m) hd (hz g (2*g-d)) hw
  apply ge_of_tendsto ((amp_limit hc (stair (n := n) (first n)) n).sub (wind_limit hc n false))
  filter_upwards [hi] with k hk
  exact (div_le_div_of_nonneg_right hk hb.le).trans
    (ren_gap hc hR hl he (by unfold g; omega) (by unfold g; omega) k)

end Clock
end Half
