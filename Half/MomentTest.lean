module

public import Half.Below
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A norm test using only the limits of the dyadic reflected traces. -/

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

variable {J : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {F G : ∀ k, Mat (J k) ℝ} {l : ℕ → ℝ}


def Sample (F : ∀ k, Mat (J k) ℝ) (l : ℕ → ℝ) :=
  ∀ n : ℕ, n ≠ 0 → Tendsto (fun k => moment (F k) n) atTop (𝓝 (l n))

def Growth (l : ℕ → ℝ) (c : ℝ) :=
  ∃ D : ℝ, ∀ᶠ j : ℕ in atTop, l (2^j) ≤ D * (c^2)^(2^j)

theorem Sample.nn (h : Sample F l) (hn : n ≠ 0) : 0 ≤ l n :=
  ge_of_tendsto (h n hn) (Eventually.of_forall fun k => moment_nn (F k) n)

theorem Below.bigger (b : Below F c) (hc : 0 < c) (h : Sample F l)
    (hm : m ≠ 0) (hn : m ≤ n) : l n ≤ (c^2)^(n-m) * l m := by
  have hx : Tendsto (fun k => moment (F k) (n-m+m)) atTop (𝓝 (l n)) := by
    rw [Nat.sub_add_cancel hn]
    exact h n (by omega)
  exact b.higher hc (h m hm) hx

theorem Below.growth (b : Below F c) (hc : 0 < c) (h : Sample F l) :
    Growth l c := by
  refine ⟨l 1 / c^2,Eventually.of_forall fun i => ?_⟩
  have he := b.bigger hc h (m := 1) (n := 2^i) one_ne_zero (by have := (Nat.lt_two_pow_self : i < 2^i); omega)
  apply he.trans_eq
  conv_rhs => rhs; arg 2; rw [← Nat.sub_add_cancel ((by have := (Nat.lt_two_pow_self : i < 2^i); omega : 1 ≤ 2^i))]
  rw [pow_add,pow_one]
  field_simp

theorem Sample.below (h : Sample F l) (hc : 0 < c) (g : Growth l c) : Below F c := by
  apply below_of_trace hc
  intro d hd
  obtain ⟨D,hD⟩ := g
  have hu : 1 < d^2/c^2 := (one_lt_div (by positivity)).mpr (by gcongr)
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt D hu
  obtain ⟨i,hi,hg⟩ := ((eventually_ge_atTop q).and hD).exists
  have ht := hq.trans_le (pow_le_pow_right₀ hu.le (hi.trans ((Nat.lt_two_pow_self : i < 2^i)).le))
  rw [div_pow,lt_div_iff₀ (by positivity)] at ht
  exact ⟨2^i,by positivity,_,hg.trans_lt ht,h _ (by positivity)⟩

theorem compare {g : ℕ → ℝ} (hc : 0 < c) (a : Sample F l) (b : Sample G g)
    (he : ∀ n, n ≠ 0 → l n ≤ g n) (h : Below G c) : Below F c := by
  obtain ⟨D,hD⟩ := h.growth hc b
  refine a.below hc ⟨D,?_⟩
  filter_upwards [hD] with i hi using (he _ (by positivity)).trans hi

end Form
end Half
