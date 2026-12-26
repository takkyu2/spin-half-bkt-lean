module

public import Half.ProgramRange
public import Half.ProgramShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A finite schedule containing every displacement and every trial index at each dyadic scale. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


abbrev Code (r : ℕ) := Fin (r+1) × Fin (r+1) × Fin r

def decode (d : Code r) : Move := ⟨d.1.val,d.2.1.val,d.2.2.val⟩

def batch (r : ℕ) : List Move := List.ofFn fun i => decode ((Fintype.equivFin (Code r)).symm i)

def program : ℕ → List Move
  | 0 => []
  | n+1 => program n ++ batch (2^(n+1))

theorem batch_mem : h ∈ batch r ↔ h.Fits r ∧ h.ticket < r := by
  rw [batch,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Nat.le_of_lt_succ (Fin.isLt _),Nat.le_of_lt_succ (Fin.isLt _)⟩,Fin.isLt _⟩
  intro hu
  let d : Code r := (⟨h.x,by have := hu.1.1; omega⟩,⟨h.y,by have := hu.1.2; omega⟩,
    ⟨h.ticket,hu.2⟩)
  exact ⟨Fintype.equivFin _ d,by rw [Equiv.symm_apply_apply]; rfl⟩

theorem batch_fits (r : ℕ) : Fits r (batch r) := fun _ h => (batch_mem.mp h).1

theorem batch_length (hr : 1 ≤ r) : (batch r).length ≤ 4*r^3 := by
  simp only [batch, List.length_ofFn,Code,Fintype.card_prod,Fintype.card_fin]
  calc
    _ ≤ 2*r*(2*r*r) := by gcongr <;> omega
    _ = _ := by ring

theorem program_fits (n : ℕ) : Fits (2^n) (program n) := by
  induction n with
  | zero => simp [program,Fits]
  | succ n ih =>
    intro h hh
    rw [program,List.mem_append] at hh
    exact hh.elim ((ih.upper (by rw [pow_succ]; omega)) h) (batch_fits _ h)

theorem program_length (n : ℕ) : (program n).length ≤ 8*(2^n)^3 := by
  induction n with
  | zero => simp [program]
  | succ n ih =>
    rw [program,List.length_append]
    refine (Nat.add_le_add ih (batch_length (one_le_pow₀ (by omega)))).trans ?_
    rw [pow_succ 2 n]
    nlinarith [(show 0 ≤ (2^n:ℕ)^3 by omega)]

theorem enough (hh : h.Fits (2^r)) (hi : h.ticket < 2^r) (hr : 0 < r) :
    h ∈ program r := by
  cases r with
  | zero => omega
  | succ r =>
    rw [program,List.mem_append]
    exact Or.inr (batch_mem.mpr ⟨hh,hi⟩)

theorem program_prefix (he : s ≤ r) : ∃ H, program r = program s ++ H := by
  induction r, he using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ r _ ih =>
    obtain ⟨H,hH⟩ := ih
    exact ⟨H++batch (2^(r+1)),by rw [program,hH,List.append_assoc]⟩

theorem scope (n : ℕ) :
    (program n).length * (3*2^n+1) ≤ 32*(2^n)^4 := by
  have hr : 0 < (2:ℕ)^n := by positivity
  calc
    _ ≤ (8*(2^n)^3) * (4*2^n) := Nat.mul_le_mul (program_length _) (by omega)
    _ = _ := by ring


end Vortex

end Sheet
end Half
