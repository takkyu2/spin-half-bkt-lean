module

public import Half.IntegerCurl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Quantization of the circulation, allowing phase increments of exactly a half turn. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase

variable {x y z a : P} {b c : Bool} {n j k r s : ℕ}


structure Scene where
  node : P → Node
  light : Lights

namespace Scene

variable (S : Scene)

def link (b : Bool) (x : P) := jump b (S.node x) (S.node (x+e b))
def initial (x : P) : ℤ := ⌊curl S.link x / 4⌋

theorem link_abs (b : Bool) (x : P) : |S.link b x| ≤ 2 := jump_abs ..

theorem link_turn (b : Bool) (x : P) :
    turn (S.link b x) = (S.node (x+e b)).1 - (S.node x).1 := jump_turn ..

theorem quantized (x : P) : curl S.link x = 4 * (S.initial x:ℝ) := by
  have he : turn (curl S.link x) = 0 := by
    simp only [curl,map_add,map_sub,link_turn,add_right_comm x (e false) (e true)]
    abel
  obtain ⟨k,hk⟩ := turn_zero.mp he
  rw [initial,hk,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),Int.floor_intCast]

theorem bounded (x : P) : |S.initial x| ≤ 2 := by
  have he := S.quantized x
  rw [curl] at he
  have hh (d y) := abs_le.mp (S.link_abs d y)
  have hr : |(S.initial x:ℝ)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hh false x,hh true x,hh false (x+e true),hh true (x+e false)]
  exact_mod_cast hr

theorem large_link (hu : S.initial x ≠ 0) :
    1 ≤ |S.link false x| ∨ 1 ≤ |S.link true (x+e false)| ∨
    1 ≤ |S.link false (x+e true)| ∨ 1 ≤ |S.link true x| := by
  by_contra! h
  have he := S.quantized x
  rw [curl] at he
  have ha : |(S.initial x:ℝ)| < 1 := by
    simp only [abs_lt] at *
    constructor <;> linarith
  have ht : |S.initial x| < 1 := by exact_mod_cast ha
  rw [abs_lt] at ht
  omega

theorem initial_eq {T : Scene} (h : ∀ y, Near 2 y x → S.node y = T.node y) :
    S.initial x = T.initial x := by
  have h₁ (b) := h _ ((near_e b x).upper (by decide : 1 ≤ 2))
  have h₂ (b c) := h _ ((near_e b (x+e c)).plus (near_e c x))
  simp only [initial,curl,link,h x (.self ..),h₁,h₂]

end Scene


end Vortex

end Sheet
end Half
