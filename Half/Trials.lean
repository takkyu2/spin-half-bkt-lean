module

public import Half.IntegerCurl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! A finite deterministic program of mutual offers, and its accumulated edge correction. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


def run (L : Lights) (q : Field) : List Move → Field
  | [] => q
  | h::H => run L (advance L q h) H

def deposit (L : Lights) (q : Field) : List Move → FormI
  | [] => 0
  | h::H => erase L q h + deposit L (advance L q h) H

def Fits (r : ℕ) (H : List Move) := ∀ h ∈ H, h.Fits r

variable {H : List Move}

theorem Fits.tail (u : Fits r (h::H)) : Fits r H := fun g hg => u g (List.mem_cons_of_mem _ hg)
theorem Fits.head (u : Fits r (h::H)) : h.Fits r := u _ (List.mem_cons_self ..)
theorem Fits.upper (u : Fits r H) (hs : r ≤ s) : Fits s H :=
  fun g hg => ⟨(u g hg).1.trans hs,(u g hg).2.trans hs⟩

theorem run_append (L : Lights) (q : Field) (F H : List Move) :
    run L q (F++H) = run L (run L q F) H := by
  induction F generalizing q with
  | nil => rfl
  | cons h F ih => rw [List.cons_append,run,run,ih]

theorem deposit_append (L : Lights) (q : Field) (F H : List Move) :
    deposit L q (F++H) = deposit L q F + deposit L (run L q F) H := by
  induction F generalizing q with
  | nil => simp [deposit,run]
  | cons h F ih => rw [List.cons_append,deposit,deposit,run,ih,add_assoc]

theorem remaining (L : Lights) (q : Field) (H : List Move) : Remains (run L q H) q := by
  induction H generalizing q with
  | nil => exact Remains.refl q
  | cons h H ih => exact (ih _).trans (survives L q h)

theorem resolved_in (q : Field) (hh : h ∈ H) (u : accepts L h x d) :
    Alike (run L q H x) (run L q H (x+h.toP d)) := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hh
  rw [run_append,run]
  exact (remaining L _ V).alike (resolved _ u)

theorem curl_deposit (L : Lights) (q : Field) (H : List Move) (x : P) :
    curl (deposit L q H) x = q x - run L q H x := by
  induction H generalizing q with
  | nil => simp [deposit,run,curl_zero]
  | cons h H ih =>
    rw [deposit,run,curl_plus,curl_erase,ih]
    abel

theorem Reflected.roll (u : Reflected b a L M q p) (H : List Move) :
    Reflected b a L M (run L q H) (run M p H) := by
  induction H generalizing q p with
  | nil => exact u
  | cons h H ih => exact ih (u.advance_eq _)

theorem Reflected.deposit_eq (u : Reflected b a L M q p) (H : List Move) (c : Bool) (x : P) :
    deposit L q H c x = modSign b c * deposit M p H c (onEdge b c a x) := by
  induction H generalizing q p with
  | nil => simp [deposit]
  | cons h H ih =>
    rw [deposit,deposit,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,mul_add,
      u.erase_eq,ih (u.advance_eq _)]

theorem deposit_bound (L : Lights) (u : Fits r H) (hh : ∀ z, |q z| ≤ 2) (c : Bool) (x : P) :
    |deposit L q H c x| ≤ 8*r*(H.length:ℤ) := by
  induction H generalizing q with
  | nil => simp [deposit]
  | cons h H ih =>
    simp only [deposit,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (abs_add_le ..).trans ((add_le_add (erase_bound _ u.head hh _ _)
      (ih u.tail (fun z => ((survives L q h).abs z).trans (hh z)))).trans ?_)
    exact le_of_eq (by ring)


end Vortex

end Sheet
end Half
