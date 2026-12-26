module

public import Half.ColumnField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded function of an entire ribbon sequence can be inserted in a single strip. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

open scoped Matrix

variable {l m : ℕ}

def move (c : ℝ) (v : Ribbon p k) : TM p k := Matrix.of fun s t => unit c s t v

def batch (c : ℝ) (w : List (Ribbon p k)) := (w.map (move c)).prod

def block (l : ℕ) (c : ℝ) (F : List (Ribbon p k) → ℝ) : TM p k :=
  ∑ v : Fin l → Ribbon p k, F (List.ofFn v) • batch c (List.ofFn v)

theorem block_concat (c : ℝ) {F G H : List (Ribbon p k) → ℝ}
    (h : ∀ u v, u.length = l → v.length = m → H (u++v) = F u * G v) :
    block (l+m) c H = block l c F * block m c G := by
  rw [block,block,block,← Equiv.sum_comp (Fin.appendEquiv l m),Fintype.sum_prod_type,
    Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change H (List.ofFn (Fin.append u v)) • batch c (List.ofFn (Fin.append u v)) = _
  rw [List.ofFn_fin_append,h _ _ (List.length_ofFn ..) (List.length_ofFn ..),
    batch,batch,batch,List.map_append,List.prod_append,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]

theorem block_one (p k : ℕ) (c : ℝ) (l : ℕ) :
    block l c (fun _ => 1) = bare p k c ^ l := by
  simp only [block,one_smul,batch]
  have he : bare p k c = ∑ v : Ribbon p k, move c v := by
    ext i j
    simp [bare,transfer,Matrix.sum_apply,move]
  rw [he,ordered_pow]

theorem batch_nn (hc : 0 ≤ c) (w : List (Ribbon p k)) : PositiveEntries (batch c w) := by
  induction w with
  | nil => exact positive_one
  | cons v w ih =>
    rw [batch,List.map_cons,List.prod_cons]
    exact PositiveEntries.mul (fun i j => unit_nn hc _ _ _) ih

theorem block_abs (hc : 0 ≤ c) {F : List (Ribbon p k) → ℝ}
    (h : ∀ w, |F w| ≤ 1) (l : ℕ) (i j : Ribbon p k) :
    |block l c F i j| ≤ (bare p k c ^ l) i j := by
  rw [← block_one,block,block,Matrix.sum_apply,Matrix.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [one_smul,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (batch_nn hc _ _ _)]
  exact mul_le_of_le_one_left (batch_nn hc _ _ _) (h _)

def reflect (w : List (Ribbon p k)) := w.reverse.map (rev p k)

theorem batch_rev (c : ℝ) (w : List (Ribbon p k)) : (batch c w)ᵀ = batch c (reflect w) := by
  have hv (v : Ribbon p k) : (move c v)ᵀ = move c (rev p k v) := by
    ext i j; exact unit_rev ..
  induction w with
  | nil => simp [batch,reflect]
  | cons v w ih =>
    rw [show batch c (v::w) = move c v * batch c w from rfl,transpose_mul,ih,hv]
    simp [batch,reflect]

def reflectPerm (l p k : ℕ) := (Fin.revPerm (n := l)).arrowCongr (rev p k)

theorem reflect_perm (v : Fin l → Ribbon p k) :
    List.ofFn (reflectPerm l p k v) = reflect (List.ofFn v) := by
  apply List.ext_getElem
  · simp [reflect]
  intro i hi hj
  unfold reflect at hj ⊢
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_reverse,List.getElem_ofFn]
  simp only [reflectPerm,Equiv.arrowCongr_apply,Fin.revPerm_symm,Function.comp_apply,
    Fin.revPerm_apply]
  congr 2
  exact Fin.ext (by simp [Fin.val_rev,Nat.sub_sub,Nat.add_comm])

def sumRod (w : List (Ribbon p k)) := (w.map rod).sum

def front (p k : ℕ) (c : ℝ) (l : ℕ) : TM p k := block l c sumRod

theorem sumRod_rev (w : List (Ribbon p k)) : sumRod (reflect w) = -sumRod w := by
  induction w with
  | nil => simp [sumRod,reflect]
  | cons v w ih =>
    simp [reflect,sumRod] at ih ⊢
    rw [rod_rev,ih]

theorem front_skew (p k : ℕ) (c : ℝ) (l : ℕ) : (front p k c l)ᵀ = -front p k c l := by
  rw [front,block,transpose_sum,← sum_neg_distrib]
  refine Fintype.sum_equiv (reflectPerm l p k) _ _ fun v => ?_
  rw [transpose_smul,batch_rev,reflect_perm,sumRod_rev,neg_smul,neg_neg]

def reel (a : Web n p k) := List.ofFn (vRoll a ∘ zIndex n)

theorem block_trace (hc : 0 ≤ c) (n : ℕ) (F : List (Ribbon p k) → ℝ) :
    (block (side n) c F).trace = total c n p k (fun a => F (reel a)) := by
  let e : Rolls n p k ≃ (Fin (side n) → Ribbon p k) :=
    (zIndex n).symm.arrowCongr (Equiv.refl _)
  rw [block,trace_sum,← Equiv.sum_comp e,total,← Equiv.sum_comp (rollEquiv n p k).symm,
    Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [trace_smul,smul_eq_mul]
  have he : batch c (List.ofFn (e v)) = cycleProd (fun x => move c (v x)) := by
    rw [batch,List.map_ofFn]; rfl
  rw [he,cycle_trace,Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [weight_eq hc,mul_comm]
  rfl

end Clock
end Half
