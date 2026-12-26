module

public import Half.RealSpectrum
public import Half.Ensemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Bilinear version of the Euclidean operator norm. -/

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


def size (u : I → ℝ) := u ⬝ᵥ u
def read (u : I → ℝ) (A : Mat I ℝ) (v : I → ℝ) := u ⬝ᵥ A *ᵥ v

def Bdd (A : Mat I ℝ) (c : ℝ) : Prop :=
  ∀ u v, 2 * read u A v ≤ c * (size u + size v)

omit [DecidableEq I] in
theorem size_nn (u : I → ℝ) : 0 ≤ size u := sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq I] in
theorem square_nn (h : Polar.Square T) (u : I → ℝ) : 0 ≤ read u T u := by
  obtain ⟨A,rfl⟩ := h
  rw [read,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  exact size_nn _

omit [DecidableEq I] in
theorem size_smul (s : ℝ) (u : I → ℝ) : size (s • u) = s^2 * size u := by
  rw [size,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]; rfl

omit [DecidableEq I] in
theorem flip (A : Mat I ℝ) (u v : I → ℝ) : read u Aᵀ v = read v A u := by
  rw [read,read,mulVec_transpose,dotProduct_comm,dotProduct_mulVec]

omit [DecidableEq I] in
theorem CS (u v : I → ℝ) : 2 * (u ⬝ᵥ v) ≤ size u + size v := by
  have h := size_nn (u - v)
  simp only [size,sub_dotProduct,dotProduct_sub,dotProduct_comm v u] at h ⊢
  linarith

section
omit [DecidableEq I]

theorem Bdd.mono (h : Bdd A c) (e : c ≤ d) : Bdd A d :=
  fun u v => (h u v).trans (mul_le_mul_of_nonneg_right e (add_nonneg (size_nn _) (size_nn _)))

theorem Bdd.tr (h : Bdd A c) : Bdd Aᵀ c := by
  intro u v; rw [flip,add_comm]; exact h v u

theorem Bdd.diag (h : Bdd A c) (u : I → ℝ) : read u A u ≤ c * size u := by
  linarith only [h u u]

theorem Bdd.plus (h : Bdd A c) (g : Bdd B d) : Bdd (A+B) (c+d) := by
  intro u v
  simp only [read,add_mulVec,dotProduct_add]
  change 2 * (read u A v + read u B v) ≤ _
  linarith only [h u v,g u v]

theorem Bdd.image (h : Bdd A c) (hc : 0 < c) (u : I → ℝ) :
    size (A *ᵥ u) ≤ c^2 * size u := by
  have he := h (A *ᵥ u) (c • u)
  rw [size_smul,read,mulVec_smul,dotProduct_smul,smul_eq_mul] at he
  unfold size at *
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [he]

theorem bound (hc : 0 < c) (h : ∀ u, size (A *ᵥ u) ≤ c^2 * size u) : Bdd A c := by
  intro u v
  have ht := CS (c • u) (A *ᵥ v)
  rw [smul_dotProduct,smul_eq_mul,size_smul] at ht
  rw [read]
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [ht,h v]

theorem Bdd.prod (h : Bdd A c) (g : Bdd B d) (hc : 0 < c) (hd : 0 < d) :
    Bdd (A*B) (c*d) := by
  apply bound (by positivity)
  intro u
  rw [← mulVec_mulVec,mul_pow,mul_assoc]
  exact (h.image hc _).trans (mul_le_mul_of_nonneg_left (g.image hd _) (sq_nonneg _))

end

end Form
end Half
