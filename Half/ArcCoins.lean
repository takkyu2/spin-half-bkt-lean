module

public import Half.ArcFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each finite time word gives a positive mixture of powers of the half-angle cosine. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Arcs

open Matrix

variable {Ω Λ X : Type} [Fintype X] [DecidableEq X]


inductive Coins : (ℝ → ℂ) → Prop
  | atom {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
      Coins (fun t => (r:ℂ) * (Real.cos (t/2) : ℂ)^j)
  | add {f g} (hf : Coins f) (hg : Coins g) : Coins (fun t => f t + g t)

variable {f g : ℝ → ℂ}

theorem Coins.mul (hf : Coins f) (hg : Coins g) : Coins (fun t => f t * g t) := by
  induction hf with
  | add _ _ i j => simp only [add_mul]; exact i.add j
  | @atom r hr j =>
    induction hg with
    | add _ _ i k => simp only [mul_add]; exact i.add k
    | @atom s hs l =>
      convert Coins.atom (mul_nonneg hr hs) (j+l) using 1
      funext t
      dsimp; rw [pow_add,Complex.ofReal_mul]; ring

theorem coins {V : Set (ℝ → Vec)} (h : Good V f) (he : V = poles) : Coins f := by
  induction h with
  | num h =>
    obtain ⟨_,hr,rfl⟩ := h
    simpa using Coins.atom hr 0
  | pair hx hy =>
    rw [he] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · simpa [basis,dot] using Coins.atom zero_le_one 0
    · simpa [basis,direction,dot] using Coins.atom zero_le_one 1
    · simpa [basis,direction,dot] using Coins.atom zero_le_one 1
    convert Coins.atom zero_le_one 0 using 1
    funext t
    simp [dot,direction,← sq]
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

variable {n p : ℕ} {c : ℝ}

def generator (n p : ℕ) (c t : ℝ) := (c:ℂ) • ∑ e : Edge n p, term e t

theorem generate (hc : 0 ≤ c) (n p : ℕ) :
    Acts (axisFold n p) poles (generator n p c) := by
  let j : Equiv.Perm (Edge n p) := ⟨flipEdge,flipEdge,edge_invol,edge_invol⟩
  have hg := Acts.sum (fun e : Edge n p => paired_term e)
  have h := hg.smul (r := (c:ℂ)/2) ⟨c/2,by positivity,by simp⟩
  convert h using 1
  funext t
  have ht : ∑ e : Edge n p, term (flipEdge e) t = ∑ e : Edge n p, term e t :=
    Equiv.sum_comp j (fun e => term e t)
  dsimp only [generator]
  rw [sum_add_distrib,ht,← two_smul ℂ,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem finite_coins (hc : 0 ≤ c) (n p k : ℕ) :
    Coins fun t => ((1 + dt k • generator n p c t)^k).trace *
      Fintype.card (Spins 0 (Rect n p)) := by
  have h := (generate hc n p).smul (r := (dt k:ℂ)) ⟨dt k,by unfold dt; positivity,rfl⟩
  simpa only [Complex.coe_smul] using coins ((Acts.unit.add h).pow k).tr rfl

theorem identify (n p : ℕ) (c t : ℝ) :
    (NormedSpace.exp (generator n p c t)).trace.re =
    Real.exp (c * Fintype.card (Edge n p)) * boxZ 0 c n p t 0 := by
  have h : generator n p c t = network 0 c (gridNet n p) (tag (angles t 0)) +
      (((c * Fintype.card (Edge n p):ℝ):ℂ)) • 1 := by
    rw [generator,network,install]
    simp only [term,sum_add_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
      smul_add,smul_smul,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [add_comm]
    congr 2
    symm
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro e _
    simp [edgeOp,gridNet,tag,angles,spinPhase,cis,seam,add_comm]
  rw [h,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_c,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul,← Complex.ofReal_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end Arcs
end Half
