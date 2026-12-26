module

public import Half.ModeGamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mixed radix coordinates for exact tilings and their cyclic edges. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half



namespace Modes

open scoped ComplexConjugate

variable {n K : ℕ} {x : ℝ}

variable {a m l p : ℕ} [NeZero n] [NeZero a] [NeZero m] [NeZero l] [NeZero p]


theorem next_val (i : ZMod n) (h : i.val+1 < n) : (i+1).val = i.val+1 := by
  simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt h

def pack (n : ℕ) (x : ZMod m × ZMod a) : ZMod n := ↑(a * x.1.val + x.2.val)

omit [NeZero n] in
theorem pack_val (h : n = a*m) (x : ZMod m × ZMod a) :
    (pack n x).val = a*x.1.val+x.2.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < a * x.1.val + a := Nat.add_lt_add_left (ZMod.val_lt x.2) _
    _ = a * (x.1.val+1) := by ring
    _ ≤ _ := h ▸ Nat.mul_le_mul_left _ (ZMod.val_lt x.1)

omit [NeZero n] in
theorem pack_inj (h : n = a*m) : Function.Injective (pack (m := m) (a := a) n) := by
  intro x y he
  have hh := congrArg ZMod.val he
  rw [pack_val h,pack_val h] at hh
  apply Prod.ext
  · apply ZMod.val_injective m
    have hd := congrArg (· / a) hh
    simpa only [Nat.mul_add_div (NeZero.pos a),Nat.div_eq_of_lt (ZMod.val_lt x.2),
      Nat.div_eq_of_lt (ZMod.val_lt y.2),add_zero] using hd
  apply ZMod.val_injective a
  have hd := congrArg (· % a) hh
  simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt (ZMod.val_lt x.2),Nat.mod_eq_of_lt (ZMod.val_lt y.2)]
    using hd

def digits (h : n = a*m) : ZMod m × ZMod a ≃ ZMod n :=
  Equiv.ofBijective (pack n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨pack_inj h,by simp only [Fintype.card_prod,ZMod.card]; rw [h,mul_comm]⟩)

theorem digits_def (h : n = a*m) (i : ZMod m) (x : ZMod a) :
    digits h (i,x) = ↑(a*i.val + x.val) := rfl

theorem digits_next (h : n = a*m) (i : ZMod m) (x : ZMod a) (hx : x.val+1 < a) :
    digits h (i,x+1) = digits h (i,x) + 1 := by
  rw [digits_def,digits_def,next_val x hx,← add_assoc,Nat.cast_add,Nat.cast_one]

def lowDigit (h : n = a*m) := ZMod.castHom (show a ∣ n from ⟨m,h⟩) (ZMod a)

theorem read_digits (h : n = a*m) (i : ZMod m) (x : ZMod a) :
    lowDigit h (digits h (i,x)) = x := by
  rw [digits_def,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,
    ZMod.natCast_zmod_val]

end Modes
end Half
