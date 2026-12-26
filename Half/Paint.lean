module

public import Half.Switch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two arbitrary local twists. Changing the selected sheet is a sign on the added bonds. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Mix

open Matrix NormedSpace

variable {X E D I : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype D] [DecidableEq D]
  [Fintype I] {c : ℝ} {n p : ℕ}


def ink (z : ℂ) (b i : Bool) :=
  if i then (z-1)/2 * chirality (!b) else (z+1)/2

def dye (u : Tags E) (p : BlockIndex (Pair E)) : ℂ :=
  ink (u (p.1.1.1,p.1.2)) p.1.2 p.1.1.2 * rotateSign p.1.1.2 p.2

omit [Fintype E] in
theorem dye_le {u : Tags E} (hu : ∀ i, ‖u i‖ ≤ 1) (p : BlockIndex (Pair E)) :
    ‖dye u p‖ ≤ 1 := by
  rcases p with ⟨⟨⟨e,i⟩,b⟩,j⟩
  have h := hu (e,b)
  have h₁ : ‖u (e,b) + 1‖ ≤ 2 := by linarith [norm_add_le (u (e,b)) 1, norm_one (α := ℂ)]
  have h₂ : ‖u (e,b) - 1‖ ≤ 2 := by linarith [norm_sub_le (u (e,b)) 1, norm_one (α := ℂ)]
  have hi : ‖chirality (!b)‖ = 1 := by cases b <;> simp [chirality]
  cases i <;> cases j <;> simp [dye,ink,rotateSign,hi] <;> linarith

def field (s : E → Bool) (u : Tags E) (j : Bool) : Tags E :=
  fun p => if s p.1 = j then u p else 1

omit [Fintype E] in
theorem field_pair (s : E → Bool) {u : Tags E} (hu : Paired u) (j : Bool) :
    Paired (field s u j) := by
  intro e b
  simp only [field,apply_ite (starRingEnd ℂ),hu e b,map_one]

theorem split_coeff (s d j b : Bool) (z : ℂ) (hz : d = false → z = 1) :
    ∑ i, (reflectSign s i * ink z b i * active (fun _ : Unit => d) ((),i)) * opposite i b j =
    if s = j then z else 1 := by
  rw [Fintype.sum_bool]
  cases d
  · cases s <;> cases j <;> simp [active,ink,reflectSign,opposite,hz rfl]
  cases s <;> cases j <;>
    simp [active,ink,reflectSign,opposite,mul_assoc,
      show chirality (!b) * chirality b = 1 by rw [mul_comm, chirality_mul]] <;> ring

theorem paint (c : ℝ) {g : Net E X} (hg : NoLoop g) (d s : E → Bool)
    {u : Tags E} (hu : Paired u) (hd : ∀ e b, d e = false → u (e,b) = 1) :
    realZ c (coupled g d) (fun p => mark s p.1.1 * dye u p) =
      netZ 0 c g (field s u false) * netZ 0 c g (field s u true) := by
  rw [← plain_partition _ _ hg (field_pair s hu _) (field_pair s hu _),cover_trace,realZ]
  congr 3
  simp only [install,twoSheet,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let w (i : Bool) := mark s (e,i) * ink (u (e,b)) b i * active d (e,i)
  calc
    _ = ∑ i, ∑ j, (w i * opposite i b j) • crossedTerm 0 g e false b j := by
      refine sum_congr rfl fun i _ => ?_
      have h := congrArg ((w i) • ·) (mode_rotate i b (copySpin 0 (g e true) b)
        (copySpin 0 (g e false) (!b)))
      simp only [copy_mode,Finset.smul_sum] at h
      simp only [dye,coupled,sheetBlock,flip,twice,crossedTerm,copySpin,w,smul_smul] at *
      simpa only [switchSheet,Bool.false_eq_true,ite_false,mul_assoc,mul_left_comm (active d (e,i) : ℂ)] using h
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      have he : ∑ i, w i * opposite i b j = if s e = j then u (e,b) else 1 :=
        split_coeff (s e) (d e) j b (u (e,b)) (hd e b)
      rw [he]
      cases j <;> rfl

theorem raw_mix (hc : 0 ≤ c) {g : Net E X} (hg : NoLoop g) (d s : E → Bool)
    {u : Tags E} (hu : Paired u) (hn : ∀ i, ‖u i‖ ≤ 1)
    (hd : ∀ e b, d e = false → u (e,b) = 1) :
    |netZ 0 c g u * netZ 0 c g (neutral E) -
      netZ 0 c g (field s u false) * netZ 0 c g (field s u true)| ≤
    realZ c (hops g d) (fun _ => 1) - realZ c (hops g d) (parity (freq s)) := by
  have h := paint c hg d (fun _ => false) hu hd
  simp only [mark,reflectSign,Bool.false_eq_true,false_and,ite_false,one_mul] at h
  change realZ c (coupled g d) (dye u) = netZ 0 c g u * netZ 0 c g (neutral E) at h
  rw [← paint c hg d s hu hd,← h]
  refine (signed hc (coupled_good g d) (dye_le hn) ?_).trans (peel hc g d s)
  intro p
  unfold mark reflectSign
  split <;> simp


end Mix
end Half
