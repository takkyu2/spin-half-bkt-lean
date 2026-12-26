module

public import Half.PatchCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform sizes of all the finite wave tests. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY hiding step

namespace Polar

open Matrix NormedSpace
open scoped Matrix

variable {X Y E I : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype E] [Fintype I] [DecidableEq I] {n p : ℕ} {b r : ℝ}

variable {U : Type} [Fintype U]

open Modes

variable [NeZero n] {T : Mesh X} {j : G n ↪ X} {ρ : M X} {K : ℕ}


def limit (n K : ℕ) : ℝ := 8 * (K:ℝ) * (n:ℝ)^2

def outgoing (K : ℕ) (k : G n) (t b : Bool) (y : G n) :=
  B K (γ k) * (φ k t y - φ k t (y+step b))

def fieldMode (K : ℕ) (j : G n ↪ X) (k : G n) (t : Bool) :=
  launch j (outgoing K k t)

variable {J : U → G n ↪ X}

theorem test_sizes (h : Exclusive J) (T : Mesh X) {f : G n → ℝ} {v : Bool → G n → ℝ}
    (hf : ∀ y, |f y| ≤ K) (hv : ∀ b y, |v b y| ≤ 2*K) :
    Tests (links T) (fun u => put (J u) f) (fun u => launch (J u) v) (limit n K) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have hn' : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hn
  have hk : (K:ℝ) * n^2 ≤ limit n K := by
    unfold limit; linarith [show 0 ≤ (K:ℝ)*n^2 by positivity]
  refine ⟨h.launch (fun _ => v),fun x => h.single (fun _ => f) x (fun _ y =>
    (hf y).trans ((le_mul_of_one_le_right (by positivity) hn').trans hk)),?_,?_,?_⟩
  · rw [placed_norm,← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun u _ => ?_
    calc
      _ ≤ ∑ _ : G n, (K:ℝ)^2 :=
        sum_le_sum fun y _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
      _ ≤ _ := by
        rw [sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow]
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hk 2)
        rw [mul_pow,mul_comm]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  · intro u i
    rw [test_put]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : G n, (K:ℝ) := sum_le_sum fun y _ => by
        rw [abs_mul,spins,val_abs,mul_one]; exact hf y
      _ ≤ _ := by rw [sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow,mul_comm]; exact hk
  intro u i
  rw [drive_launch]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : G n, 4*(K:ℝ) := by
      refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      have hh := abs_sub (spins (J u) i y) (exits T (J u) i b y)
      simp only [spins,exits,val_abs] at hh
      rw [abs_mul]
      refine (mul_le_mul (hv b y) hh (abs_nonneg _) (by positivity)).trans ?_
      linarith
    _ = _ := by
      simp only [sum_const,card_univ,Modes.card,nsmul_eq_mul,Nat.cast_pow,Fintype.card_bool,
        Nat.cast_ofNat,limit]
      ring

omit [Fintype X] in
theorem put_scale (j : G n ↪ X) (v : G n → ℝ) (d : ℝ) :
    put j (fun y => d * v y) = fun x => d * put j v x := by
  funext x
  simp [put,Finset.mul_sum,mul_ite]

theorem mode_tests (h : Exclusive J) (T : Mesh X) (K : ℕ) (k : G n) (t : Bool) :
    Tests (links T) (fun u => probeMode K (J u) k t) (fun u => fieldMode K (J u) k t) (limit n K) := by
  have hh : ∀ y, |A K (γ k) * φ k t y| ≤ K := fun y => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_phi ..)).trans (A_le _ (abs_gamma k))
  have hv : ∀ b y, |outgoing K k t b y| ≤ 2*K := by
    intro b y
    rw [outgoing,abs_mul,mul_comm]
    exact mul_le_mul ((abs_sub ..).trans (by linarith [abs_phi k t y,abs_phi k t (y+step b)]))
      (B_le _ (abs_gamma k)) (abs_nonneg _) (by norm_num)
  have he := test_sizes h T hh hv
  simp only [put_scale] at he
  exact he

end Polar
end Half
