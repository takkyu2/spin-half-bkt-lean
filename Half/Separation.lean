module

public import Half.GapScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strictly positive minimum-mode gap on every fixed-temperature massless ray point. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {b : ℝ}

def F (b : ℝ) (n : ℕ) (q : ℝ) := transverse (b/2) n q

theorem U_units (b : ℝ) (n : ℕ) (i : Bool) : U 0 n 1 (b/2) i = stiff b n i := by
  have h : twistedZ 0 n 1 (b/2) i = twist b n i := by
    funext t
    rw [twist,square_box,square_box,mul_one,div_eq_mul_one_div]
  rw [U,stiff,h]

theorem zero_F (hb : 0 ≤ b) (n : ℕ) (i : Bool) : F b n 0 = stiff b n i :=
  (mode_zero (show 0 ≤ b/2 by positivity) n i).trans (U_units ..)

theorem F_bounds (hb : 0 ≤ b) (n : ℕ) (q : ℝ) : 0 ≤ F b n q ∧ F b n q ≤ b/2 :=
  ⟨mode_nonneg (by positivity) _ _,mode_bound (by positivity) _⟩

theorem strict_lowest (hb : 0 < b) (hz : μ b = 0) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
      stiff b (2*j) i + ε ≤ F b (2*j) (first (2*j)) := by
  let c := b/2
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨l,hl⟩ := choose_scale c
  let r := (2:ℝ)^l
  let m := 3*l
  let e := award c r m
  have hpos : 0 < e := award_pos hc (by unfold r; positivity) m
  have hq : Tendsto (fun j : ℕ => first (2*j)) atTop (𝓝 0) :=
    even_size_top.const_div_atTop _
  have he : Tendsto (fun j : ℕ => c * (2*first (2*j) + first (2*j)^2)) atTop (𝓝 0) := by
    simpa using ((hq.const_mul 2).add (hq.pow 2)).const_mul c
  refine ⟨e/2,half_pos hpos,?_⟩
  filter_upwards [he.eventually_lt_const (half_pos hpos),eventually_ge_atTop (24*2^m)] with j hj hN
  have hu : 1/10 < U 0 (2*j) 1 c false := by
    rw [U_units]
    exact lt_trans (by norm_num) ((even_test hb hz j false).1.trans_le (even_test hb hz j false).2)
  have h₁ : r^3 = ((2^m:ℕ):ℝ) := by
    unfold m r
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm l]
  have h₂ : Even (side (2*j)) := by unfold side; exact (even_two_mul _).add (by decide)
  have ha := opposite hc hl m h₁ h₂ (by unfold side; omega) hu
  have ht := stair_bound hc (2*j) (first_pos (2*j))
  have hi : U 0 (2*j) 1 c false = stiff b (2*j) i := by
    rw [← mode_zero hc,← U_units,← mode_zero hc]
  change stiff b (2*j) i + e / 2 ≤ transverse c (2*j) (first (2*j))
  change e ≤ _ at ha
  linarith only [ha,ht,hi,hj]

theorem minimum_gap (hb : 0 < b) (hz : μ b = 0) (i : Bool) :
    0 < liminf (fun j : ℕ => F b (2*j) (first (2*j)) - stiff b (2*j) i) atTop := by
  obtain ⟨e,he,h⟩ := strict_lowest hb hz i
  have hu : ∀ᶠ j : ℕ in atTop, F b (2*j) (first (2*j)) - stiff b (2*j) i ≤ b/2 :=
    Eventually.of_forall fun j => by
      linarith only [(F_bounds hb.le (2*j) (first (2*j))).2,all_test hb hz (2*j) i]
  exact he.trans_le (le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (h.mono fun j hj => by linarith only [hj]))

theorem even_bounds (hb : 0 < b) (hz : μ b = 0) (i : Bool) :
    0 < liminf (fun j : ℕ => stiff b (2*j) i) atTop ∧
    liminf (fun j : ℕ => stiff b (2*j) i) atTop ≤ limsup (fun j : ℕ => stiff b (2*j) i) atTop := by
  have hu := isBoundedUnder_of_eventually_le (u := fun j : ℕ => stiff b (2*j) i)
    (f := atTop) (Eventually.of_forall fun j => kinetic hb.le (2*j) i)
  have hl : ∀ᶠ j : ℕ in atTop, 91/1000 ≤ stiff b (2*j) i :=
    Eventually.of_forall fun j => (all_test hb hz (2*j) i).le
  exact ⟨lt_of_lt_of_le (by norm_num) (le_liminf_of_le hu.isCoboundedUnder_ge hl),
    liminf_le_limsup hu (isBoundedUnder_of_eventually_ge hl)⟩

end Clock
end Half
