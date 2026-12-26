module

public import Half.HopCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Folding paired sites while retaining an independent auxiliary copy at fixed sites. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator Kronecker

variable {X D L : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

def localWord (F : X → L → Mat D ℂ) (a : X × L) := atSlot a.1 (F a.1 a.2)

theorem local_words (F : X → L → Mat D ℂ) (w : List (X × L)) :
    ∃ f : X → List L, (w.map (localWord F)).prod = tensor (fun x => ((f x).map (F x)).prod) := by
  induction w with
  | nil => exact ⟨fun _ => [],tensor_one.symm⟩
  | cons a w ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨fun x => if x = a.1 then a.2 :: f x else f x,?_⟩
    rw [List.map_cons,List.prod_cons,hf]
    change tensor (here a.1 (F a.1 a.2)) * _ = _
    rw [tensor_mul]
    congr 1
    funext x
    by_cases he : x = a.1 <;> simp [here,he]

theorem trace_locally {F : X → L → Mat D ℂ} (h : ∀ x, TraceGood (F x)) :
    TraceGood (localWord F) := by
  intro w
  obtain ⟨f,hf⟩ := local_words F w
  rw [hf,tensor_trace]
  exact realNN_prod fun _ _ => h _ _

structure Fold (X : Type) where
  r : X → X
  inside : X → Prop
  inv : ∀ x, r (r x) = x
  disjoint : ∀ x, inside x → ¬inside (r x)
  either : ∀ x, inside x ∨ inside (r x) ∨ r x = x

namespace Fold

variable (f : Fold X)

def reflection : Equiv.Perm X := ⟨f.r,f.r,f.inv,f.inv⟩

def move (a : X × Bool) : X × Bool :=
  if a.2 then if f.inside a.1 then (f.r a.1,false) else a
  else if f.inside (f.r a.1) then (f.r a.1,true) else a

omit [Fintype X] [DecidableEq X] in
theorem move_twice (a : X × Bool) : f.move (f.move a) = a := by
  rcases a with ⟨x,_|_⟩
  · by_cases h : f.inside (f.r x) <;> simp [move,f.inv,h]
  by_cases h : f.inside x <;> simp [move,f.inv,h]

def swapCopies : Equiv.Perm (X × Bool) := ⟨f.move,f.move,f.move_twice,f.move_twice⟩

abbrev Aux (X : Type) := X → Digit 0 × Digit 0

def pack : SpinMat 0 X →ₐ[ℂ] Mat (Aux X) ℂ :=
  (renameMat (fuse X (Digit 0))).toAlgHom.comp <|
  (renameMat (renameSites (Digit 0) f.swapCopies)).toAlgHom.comp <|
  (renameMat (fuse X (Digit 0))).symm.toAlgHom.comp (duplicated false)

theorem pack_spin (x : X) (b : Bool) :
    f.pack (siteSpin 0 x b) =
      atSlot (f.move (x,false)).1 (replica (f.move (x,false)).2 (spinOp 0 (branch b))) := by
  let T := spinOp 0 (branch b)
  change renameMat (fuse X (Digit 0)) (renameMat (renameSites (Digit 0) f.swapCopies)
    ((renameMat (fuse X (Digit 0))).symm (duplicated false (atSlot x T)))) = _
  rw [← fuse_slot,AlgEquiv.symm_apply_apply,rename_slot]
  change renameMat (fuse X (Digit 0)) (atSlot (f.move (x,false)) T) = _
  generalize f.move (x,false) = p
  rcases p with ⟨y,i⟩
  rw [fuse_slot,dup_slot]

theorem pack_trace (M : SpinMat 0 X) :
    (f.pack M).trace = M.trace * Fintype.card (Spins 0 X) := by
  let e := fuse X (Digit 0)
  change (renameMat e (renameMat (renameSites (Digit 0) f.swapCopies)
    ((renameMat e).symm (duplicated false M)))).trace = _
  rw [rename_trace,rename_trace,← rename_trace e,AlgEquiv.apply_symm_apply,
    ← mul_one (duplicated false M),← map_one (duplicated true),dup_trace,trace_one]

def alphabet (x : X) (a : Color) : PairMat 0 :=
  if f.inside x then mixed (physical 0) a else physical 0 (false,branch a.2)

theorem good : TraceGood (localWord f.alphabet) := by
  apply trace_locally
  intro x
  by_cases h : f.inside x
  · rw [show f.alphabet x = mixed (physical 0) by funext a; simp [alphabet,h]]
    exact mixed_nn 0
  apply good_of_entries
  rintro a ⟨i,u⟩ ⟨j,v⟩
  simp only [alphabet,h,ite_false,physical,replicated,replica_zero,kroneckerMap_apply,Matrix.one_apply]
  split
  · rw [mul_one]
    cases a.2
    · exact ⟨_,plus_nn 0 i j,rfl⟩
    exact ⟨_,plus_nn 0 j i,rfl⟩
  exact ⟨0,le_rfl,by simp⟩

def Pos (A : SpinMat 0 X) := Generated (localWord f.alphabet) (f.pack A)

variable {f} {A B : SpinMat 0 X}

theorem Pos.tr (h : f.Pos A) : 0 ≤ A.trace.re := by
  have ht := (Generated.trace h f.good).re
  rw [pack_trace,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero] at ht
  exact nonneg_of_mul_nonneg_left ht (by positivity)

theorem Pos.one (f : Fold X) : f.Pos 1 := by unfold Pos; rw [map_one]; exact .one
theorem Pos.mul (ha : f.Pos A) (hb : f.Pos B) : f.Pos (A*B) := by
  unfold Pos; rw [map_mul]; exact Generated.mul ha hb
theorem Pos.add (ha : f.Pos A) (hb : f.Pos B) : f.Pos (A+B) := by
  unfold Pos; rw [map_add]; exact Generated.add ha hb
theorem Pos.smul {a : ℂ} (ha : RealNN a) (hb : f.Pos B) : f.Pos (a • B) := by
  unfold Pos; rw [map_smul]; exact Generated.smul ha hb
theorem Pos.sum {I : Type} [Fintype I] {T : I → SpinMat 0 X} (h : ∀ i, f.Pos (T i)) :
    f.Pos (∑ i, T i) := by
  unfold Pos; rw [map_sum]; exact Generated.sum fun i _ => h i
theorem Pos.expPos (ha : f.Pos A) : f.Pos (exp A) := by
  unfold Pos
  have he : f.pack (exp A) = exp (f.pack A) :=
    map_exp f.pack f.pack.toLinearMap.continuous_of_finiteDimensional A
  rw [he]
  exact Generated.expPos ha

end Fold
end Half
