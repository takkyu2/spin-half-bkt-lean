module

public import Half.Boost
public import Half.Switch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Cost of the added crossed bonds and of a lifted scalar potential. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


open Clock

variable {g : Net E X} {d s : E → Bool} {f : X → ℝ} {t : ℝ}

def base (a : Lift E) : ℝ := if a.1.2 then 0 else 1
def slope (g : Net E X) (f : X → ℝ) (e : E) := f (g e true) - f (g e false)
def bill (g : Net E X) (d : E → Bool) (f : X → ℝ) :=
  ∑ e, ((if d e then 2 else 0) + slope g f e ^ 2)
def rate (g : Net E X) (d : E → Bool) (f : X → ℝ) (p : Lift E × Bool) : ℝ :=
  if p.1.1.2 then active d p.1.1 else
  if p.1.2 then 1 else Real.exp (-slope g f p.1.1.1 * signStep p.2)
def atHeight (g : Net E X) (d s : E → Bool) (f : X → ℝ) (t : ℝ) :=
  ∀ e, d e = true → ∀ b, f (g e b) = if s e then t else 0

theorem baseline (hg : NoLoop g) (c : ℝ) :
    netZ 0 c (tower g) (unoriented base) = netZ 0 c g (neutral E) ^ 2 := by
  rw [← plain_square _ _ hg (neutral_paired E),tower,cover_trace,cover_trace]
  congr 3
  simp only [twoSheet,unoriented,base,Fintype.sum_prod_type,flip]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp [plainSheets,common,neutral,crossedTerm,twice]

theorem remove (c : ℝ) (h : atHeight g d s f t) :
    realZ c (hops g d) (boost (freq s) t) =
      netZ 0 c (tower g) (fun p => rate g d f p) := by
  let u : Tags (Lift E) := fun p => boost (freq s) t p * active d p.1.1
  have he : realZ c (hops g d) (boost (freq s) t) = netZ 0 c (tower g) u := by
    simp only [netZ,realZ,hops,u,install,smul_smul]
  rw [he]
  apply real_gauge _ _ (fun x => if x.2 then 0 else -f x.1)
  rintro ⟨⟨e,i⟩,j⟩ b
  simp only [u,boost,← Complex.ofReal_mul]
  congr 1
  cases i
  · cases j <;> simp [freq,rate,active,signStep,tower,twice,cover,switchSheet,flip,slope,
      sub_eq_add_neg,add_comm]
  cases hd : d e
  · simp [rate,active,hd]
  have he := h e hd
  cases h' : s e <;> cases j <;> cases b <;>
    simp [freq,rate,active,hd,h',signStep,tower,twice,cover,switchSheet,flip,he,
      ← Real.exp_add]

omit [Fintype E] [Fintype X] [DecidableEq X] in
theorem mean_eq (g : Net E X) (d : E → Bool) (f : X → ℝ) (e : E) (i j : Bool) :
    mean (rate g d f) ((e,i),j) =
      if i then active d (e,i) else if j then 1 else Real.cosh (slope g f e) := by
  cases i <;> cases j <;> simp [mean,rate,signStep,Real.cosh_eq]

omit [Fintype E] [Fintype X] [DecidableEq X] in
theorem rate_ge (g : Net E X) (d : E → Bool) (f : X → ℝ) (a : Lift E) :
    base a ≤ mean (rate g d f) a := by
  rcases a with ⟨⟨e,i⟩,j⟩
  rw [mean_eq]
  cases i <;> cases j <;> cases h : d e <;> simp [base,active,h,Real.one_le_cosh]

omit [Fintype X] [DecidableEq X] in
theorem total_le (d : E → Bool) (hf : ∀ e, |slope g f e| ≤ 1) :
    ∑ a, (mean (rate g d f) a - base a) ≤ bill g d f := by
  simp only [Fintype.sum_prod_type,mean_eq,bill]
  refine sum_le_sum fun e _ => ?_
  cases h : d e <;> simp [base,active,h] <;> linarith only [cosh_loss (hf e)]

theorem boost_le (hc : 0 ≤ c) (hg : NoLoop g) (h : atHeight g d s f t)
    (hf : ∀ e, |slope g f e| ≤ 1) :
    realZ c (hops g d) (boost (freq s) t) ≤
    Real.exp (c * bill g d f) * netZ 0 c g (neutral E) ^ 2 := by
  have hh : NoLoop (tower g) := cover_loopless (fun a => hg a.1) _
  rw [remove c h]
  refine (real_part hh _ _).trans ((extra_price hh hc (rate_ge g d f)).trans ?_)
  rw [baseline hg]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (total_le d hf) hc)) (sq_nonneg _)


end Mix
end Half
