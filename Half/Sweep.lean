module

public import Half.Carousel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Sweeping the strip over the torus with exactly one twisted wrap. -/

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

variable {s t' : ℕ} [NeZero s] [NeZero t']


def view (w : ℕ) (d : Bool) (σ : Equiv.Perm U) (x : ZMod m) (z : Panel a U m l) :
    Panel a U w l := fun y => travel d σ x z ↑(w/2 + y.val)

def sweep (d : Bool) (σ : Equiv.Perm U) (f : ZMod m → Panel a U w l → ℝ)
    (z : Panel a U m l) := ∑ x, f x (view w d σ x z)

omit [Fintype U] [Nonempty U] [NeZero l] [NeZero q] in
theorem scan (h : w = 2*q) (e : s = w*2) (b : m = s*t') (d : Bool) (σ : Equiv.Perm U)
    (u : ZMod s) (i : ZMod t') (z : Panel a U m l) :
    center h e (readSegments _ b (travel d σ (u.val:ZMod m) z) i) =
      view w d σ (digits b (i,u)) z := by
  funext x y
  have ht := Nat.mul_le_mul_left s i.val_lt
  rw [Nat.mul_succ] at ht
  have hi := x.val_lt
  have hu := u.val_lt
  have hq : q + x.val < s := by omega
  have hj : q + x.val < m := by omega
  have hp : u.val < m := by omega
  have he := pack_val b (i,u)
  have hf := pack_val b (i,(↑(q+x.val):ZMod s))
  rw [ZMod.val_natCast_of_lt hq] at hf
  rw [center,segments,view,show w/2=q by omega,travel_at,travel_at]
  change (digits b (i,u)).val = s*i.val+u.val at he
  change (digits b (i,↑(q+x.val))).val = s*i.val+(q+x.val) at hf
  rw [he,hf,ZMod.val_natCast_of_lt hj,ZMod.val_natCast_of_lt hp,
    show s*i.val + (q+x.val) + u.val = q+x.val + (s*i.val+u.val) by omega]
  have hh : digits b (i,(↑(q+x.val):ZMod s)) + (u.val:ZMod m) =
      ↑(q+x.val) + digits b (i,u) := by
    rw [digits_def,digits_def,ZMod.val_natCast_of_lt hq]
    push_cast
    ring
  rw [hh]

omit [Fintype U] [Nonempty U] [NeZero l] [NeZero q] in
theorem sweep_eq (h : w = 2*q) (e : s = w*2) (b : m = s*t') (d : Bool) (σ : Equiv.Perm U)
    (f : ZMod m → Panel a U w l → ℝ) (z : Panel a U m l) :
    (∑ u : ZMod s, bands h e b (fun i => (s:ℝ) • f (digits b (i,u)))
      (travel d σ u.val z)) = s * sweep d σ f z := by
  unfold sweep
  rw [← Equiv.sum_comp (digits b),Fintype.sum_prod_type,sum_comm]
  simp only [bands,fabric,Pi.smul_apply,smul_eq_mul,scan,Finset.mul_sum]

end Sheet
end Half
