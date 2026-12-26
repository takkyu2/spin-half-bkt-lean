module

public import Half.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing independent letters commutes with ordered matrix products. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix Modes
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ} {D S R₀ : Type} [Fintype D] [DecidableEq D] [Fintype S]
  [NeZero n] [NeZero m] [NeZero l] [NeZero a] [NeZero p]


theorem chain_sum (F : ZMod n → S → Mat D ℝ) :
    chain (fun x => ∑ y, F x y) = ∑ v : ZMod n → S, chain fun x => F x (v x) := by
  have h {m : ℕ} (f : Fin m → S → Mat D ℝ) :
      (List.ofFn fun i => ∑ y, f i y).prod =
      ∑ v : Fin m → S, (List.ofFn fun i => f i (v i)).prod := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.prod_cons,ih (fun i => f i.succ),Finset.sum_mul,
        ← Equiv.sum_comp (Fin.consEquiv (n := m) fun _ => S),Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [List.ofFn_succ,List.prod_cons]
      simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  rw [chain,Function.comp_def,h (fun i => F (idx n i))]
  symm
  exact Fintype.sum_equiv ((idx n).symm.arrowCongr (Equiv.refl _)) _ _ fun _ => rfl

theorem chain_smul (F : ZMod n → Mat D ℝ) (c : ZMod n → ℝ) :
    chain (fun x => c x • F x) = (∏ x, c x) • chain F := by
  have he {m : ℕ} (f : Fin m → Mat D ℝ) (g : Fin m → ℝ) :
      (List.ofFn fun i => g i • f i).prod = (∏ i, g i) • (List.ofFn f).prod := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,
        ih (fun i => f i.succ) (fun i => g i.succ),Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [chain,Function.comp_def,he (fun i => F (idx n i)) (fun i => c (idx n i)),Equiv.prod_comp]
  rfl

theorem chain_last (F : ZMod n → Mat D ℝ) (A : Mat D ℝ) :
    chain (fun x => if x.val+1 = n then F x * A else F x) = chain F * A := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    simp only [chain,Function.comp_def,idx_val,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      Fin.val_last,ite_true,Fin.val_castSucc,mul_assoc]
    apply congrArg (· * _)
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    rw [ite_eq_right (by omega)]

def cut {S : Type} (_h : n = m+l) (u : ZMod n → S) :=
  ((fun x : ZMod m => u x.val),(fun x : ZMod l => u ↑(m+x.val)))

def sectionEquiv (S : Type) (h : n = m+l) :
    (ZMod n → S) ≃ (ZMod m → S) × (ZMod l → S) := by
  let e := ((idx m).symm.sumCongr (idx l).symm).trans
    ((finSumFinEquiv.trans (finCongr h.symm)).trans (idx n))
  exact (e.symm.arrowCongr (Equiv.refl S)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

omit [Fintype S] in
theorem split_at (h : n = m+l) (u : ZMod n → S) : sectionEquiv S h u = cut h u := by
  rfl

def readSegments (S : Type) (h : n = a*m) :
    (ZMod n → S) ≃ (ZMod m → ZMod a → S) :=
  ((digits h).symm.arrowCongr (Equiv.refl S)).trans (Equiv.curry _ _ _)

omit [Fintype S] in
theorem segments (h : n = a*m) (u : ZMod n → S) (x : ZMod m) (y : ZMod a) :
    readSegments S h u x y = u (digits h (x,y)) := rfl

end Sheet
end Half
