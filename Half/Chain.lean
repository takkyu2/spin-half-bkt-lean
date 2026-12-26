module

public import Half.Address
public import QXY.CycleTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial slices and their concatenation, with no lower bound on length. -/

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


def idx (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

@[simp] theorem idx_val (i : Fin n) : (idx n i).val = i.val :=
  ZMod.val_natCast_of_lt i.isLt

section
variable [Monoid R₀]

def chain (f : ZMod n → R₀) := (List.ofFn (f ∘ idx n)).prod

theorem plain (A : R₀) : chain (n := n) (fun _ => A) = A^n := by
  rw [chain,Function.comp_def,List.ofFn_const,List.prod_replicate]

theorem chained (h : n = a*m) (f : ZMod n → R₀) :
    chain f = chain (fun x => chain (fun y => f (digits h (x,y)))) := by
  simp only [chain,Function.comp_def]
  rw [List.ofFn_congr h,List.ofFn_mul',List.prod_flatten,List.map_ofFn]
  simp only [Function.comp_def,digits_def,idx_val]
  rfl

theorem append (h : n = m+l) (f : ZMod n → R₀) :
    chain f = chain (fun x : ZMod m => f (↑x.val)) *
      chain (fun x : ZMod l => f (↑(m + x.val))) := by
  simp only [chain,Function.comp_def,idx_val]
  rw [List.ofFn_congr h,List.ofFn_add,List.prod_append]
  rfl

end

def rev (x : ZMod n) := -1-x

theorem rev_val (x : ZMod n) : (rev x).val = n-1-x.val := by
  have hj := x.val_lt
  have h : ((n-1-x.val:ℕ) : ZMod n) = rev x := by
    rw [Nat.cast_sub (by omega : x.val ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),
      ZMod.natCast_self,Nat.cast_one,ZMod.natCast_zmod_val,zero_sub]; rfl
  rw [← h,ZMod.val_natCast_of_lt (by omega)]

omit [NeZero n] in
@[simp] theorem rev_rev (x : ZMod n) : rev (rev x) = x := sub_sub_cancel ..

theorem chain_tr (f : ZMod n → Mat D ℝ) :
    (chain f)ᵀ = chain (fun x => (f (rev x))ᵀ) := by
  have ht (s : List (Mat D ℝ)) : s.prodᵀ = (s.reverse.map (·ᵀ)).prod := by
    induction s with
    | nil => simp
    | cons a s ih => simp [ih]
  rw [chain,ht,chain]
  congr 1
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  rw [List.getElem_map,List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  simp only [Function.comp_def,List.length_ofFn]
  congr 2
  apply ZMod.val_injective n
  rw [idx_val,rev_val,idx_val]

theorem chain_trace (f : ZMod n → Mat D ℝ) :
    (chain f).trace = ∑ s : ZMod n → D, ∏ x, f x (s (x-1)) (s x) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [chain,cyclic_trace_fin]
    symm
    refine Fintype.sum_equiv ((idx _).symm.arrowCongr (Equiv.refl D)) _ _ fun s => ?_
    symm
    refine Fintype.prod_equiv (idx _) _ _ fun i => ?_
    change f (idx _ i) (extendSlot (s (idx _ (Fin.last n))) (s ∘ idx _) i.castSucc) (s (idx _ i)) = _
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · change s (idx _ (Fin.last n)) = s ((↑(0:ℕ) : ZMod (n+1)) - 1)
      rw [Nat.cast_zero,zero_sub]
      have hh : (n : ZMod (n+1)) = -1 := by
        rw [eq_neg_iff_add_eq_zero,← Nat.cast_one (R := ZMod (n+1)),← Nat.cast_add,ZMod.natCast_self]
      exact congrArg s hh
    rw [Fin.castSucc_succ,extendSlot,Fin.cons_succ,Function.comp_apply]
    change s (j.val : ZMod (n+1)) = s ((↑(j.val+1):ZMod (n+1))-1)
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

end Sheet
end Half
