module

public import Half.LongStrip
public import QXY.SymmetricPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! The finite-word maximum with one orthogonal seam. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet

open Matrix NormedSpace Polar
open scoped Matrix

variable {n p k a m l : ℕ} {r : ℝ}

open Clock (Ribbon TM Web price bill hRoll vRoll)

open Modes hiding R

variable [NeZero a] [NeZero m] [NeZero l]

set_option synthInstance.maxSize 512

variable {U : Type} [Fintype U] [Nonempty U] {w q j : ℕ} [NeZero w] [NeZero q] [NeZero j]

open Form Cylinder

variable (hr : Ready r a) (g : a*l ≤ side p) {c d t : ℝ}


variable {I : Type} [Fintype I] [DecidableEq I]

theorem chain_word (f : ZMod j → Mat I ℝ) (s : Finset (Mat I ℝ))
    (hh : ∀ i, f i ∈ s) : chain f ∈ Board.words s j := by
  have he (u : List (Mat I ℝ)) (h : ∀ x ∈ u, x ∈ s) : u.prod ∈ Board.words s u.length := by
    induction u with
    | nil => exact Board.zero
    | cons x u ih =>
      rw [List.length_cons,List.prod_cons]
      exact Board.succ.mpr ⟨x,h _ (by simp),u.prod,ih fun a ha => h _ (by simp [ha]),rfl⟩
  have h := he (List.ofFn (f ∘ idx j)) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hh _)
  rwa [List.length_ofFn] at h

omit [NeZero j] in
theorem orthogonal_board (hj : 0 < j) (s : Finset (Mat I ℝ)) (hs : Board.Stable s)
    (h : ∀ A ∈ s, Form.moment A j ≤ c) (A B : Mat I ℝ) (ha : A ∈ Board.words s (j+j))
    (hb : Bᵀ * B = 1) : (A*B).trace ≤ c := by
  obtain ⟨X,hx,Y,hy,rfl⟩ := Board.divide ha
  have hu {T} (ht : T ∈ Board.words s (j+j)) : T.trace ≤ c := by
    obtain ⟨Z,hz,hZ⟩ := Board.maximum hs hj ht
    exact hZ.trans (h _ hz)
  have ht := Board.schwarz Y (B*X)
  rw [transpose_mul,mul_assoc,← mul_assoc Bᵀ,hb,one_mul] at ht
  rw [trace_mul_cycle]
  have h₁ := hu (Board.combine hy (Board.reflect hs hy))
  have h₂ := hu (Board.combine (Board.reflect hs hx) hx)
  rw [trace_mul_comm]
  linarith only [ht,h₁,h₂]

omit [NeZero j] in
theorem board_max (he : m = 2*j) (f : ZMod m → Mat I ℝ) (B : Mat I ℝ) (hb : Bᵀ * B = 1)
    (h : ∀ i, Form.moment (f i) j ≤ c) : (chain f * B).trace ≤ c := by
  let s := univ.image f ∪ univ.image (fun i => (f i)ᵀ)
  have hs (i) : f i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hs' (i) : (f i)ᵀ ∈ s := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have ht : Board.Stable s := by
    intro A hA
    rcases mem_union.mp hA with a|a <;> obtain ⟨i,_,rfl⟩ := mem_image.mp a
    · exact hs' _
    rw [transpose_transpose]; exact hs _
  have hm := NeZero.pos m
  apply orthogonal_board (show 0 < j by omega) s ht _ _ _ _ hb
  · intro A hA
    rcases mem_union.mp hA with a|a <;> obtain ⟨i,_,rfl⟩ := mem_image.mp a
    · exact h _
    rw [Form.moment,transpose_transpose,trace_switch_pow]
    exact h _
  rw [show j+j=m by omega]
  exact chain_word _ _ hs

end Sheet
end Half
