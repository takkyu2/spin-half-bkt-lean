module

public import Half.StageCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Recover the periodic samples at the twisted boundary by translating the column index of each velocity sensor. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


open Scene (reach)
variable {p : ℕ} {q : ℝ}


variable {M : ℕ}


def rawLink (z : Photo a K m l) (i : Sites m l) :=
  (spiral true z).link false (lift i)

def layerOn (k : ℕ) (z : Photo a K m l) (i : Sites m l) : ℝ :=
  (spiral true z).layer k false (lift i)

def applyLine (F : Photo a K m l → Sites m l → ℝ) (q : ℝ) :=
  test F (lineTest m l q)

theorem applyLine_mul (F : Photo a K m l → Sites m l → ℝ) (u q : ℝ) (z : Photo a K m l) :
    applyLine F (u*q) z = u * applyLine F q z := by
  have he : lineTest m l (u*q) = u • lineTest m l q := by
    funext i; simp only [lineTest,stripe,Pi.smul_apply,smul_eq_mul]; split <;> simp
  rw [applyLine,he,test_smul]; rfl

theorem stripe_series (n : ℕ) (q : ℝ) (z : Photo a K m l) :
    applyLine (perfect n) q z = applyLine rawLink q z +
      ∑ k ∈ range n, -4*applyLine (layerOn k) q z :=
  test_series (X:=rawLink) (F:=layerOn) _ z fun _ => Scene.corrected_sum ..

theorem score_line (A : Sensor a w (Label K)) (F : Photo a K m l → Sites m l → ℝ)
    (q : ℝ) (he : ∀ z i, A.eval true (dial K) z i = F z (cursor m l w i)) :
    A.score true (dial K) (lineTest m l q) = applyLine F q := by
  funext z
  rw [Sensor.score,applyLine,test]
  conv_rhs => rw [← Equiv.sum_comp (cursor m l w)]
  exact sum_congr rfl fun i _ => by rw [he,cursor_at]; rfl

namespace Stage

variable (H : Stage ρ a n m l p)
include H

theorem layer_price (hc : cold ρ a) (hs : Sparse hr K k) (hk : k ≤ n)
    (hq : |q| ≤ 1/(tier k:ℝ)^60) :
    (law hr H.fits m true (Label K)).Cost (applyLine (layerOn k) q)
      (1/(scale a k:ℝ)^90 * power (lineTest m l q) + leak ρ p a m) := by
  obtain ⟨j,hj,he⟩ := H.layers hk
  let : NeZero j := ⟨hj.ne'⟩
  have hw := H.layer hk
  have hm : span k*2 ≤ m := by have := H.slim; omega
  let A := lens a K k false
  rw [← score_line A _ q (fun z i => eval_layer z true i hm)]
  have ht : anchor a k ≤ l := (anchor_mono a hk).trans (by have := H.abundant; omega)
  have hv := (hs.long hc false).edge H.fits H.dl ht H.remote
    ((↑(span k*2:ℕ):ℝ) • stripe q) (by
      intro y hy; rw [Pi.smul_apply,stripe_clean q hw y hy,smul_zero])
    (lid_le (fun y => (stripe_cap q y).trans hq))
  exact (A.finite hr H.fits true (dial K) (q:=halfSpan k) rfl rfl he
    (lineTest m l q) (D:=2*bill a k) (fun _ => hv)).weaken
    (add_le_add (mul_le_mul_of_nonneg_right (total_fee _ _) (power_nn _)) le_rfl)

end Stage


end Vortex

end Sheet
end Half
