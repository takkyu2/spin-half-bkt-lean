module

public import Half.ReflectedLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Integer curl of the edge correction equals charge removed in one trial. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


variable {L M : Lights} {q p : Field} {x y z a : P} {d f : Dir} {h : Move} {b c : Bool} {r s : ℕ}


abbrev FormI := Bool → Field

def curl {S : Type} [AddCommGroup S] (F : Bool → P → S) (x : P) :=
  F false x + F true (x+e false) - F false (x+e true) - F true x

def erase (L : Lights) (q : Field) (h : Move) : FormI :=
  fun b x => if b then stream L q h false x else -stream L q h true x

theorem curl_plus (F G : FormI) (x : P) :
    curl (F+G) x = curl F x + curl G x := by simp [curl]; abel

theorem curl_zero (x : P) : curl (0 : FormI) x = 0 := by simp [curl]

theorem divergence (L : Lights) (q : Field) (h : Move) (c : Bool) (x : P) :
    stream L q h c (x+e c) - stream L q h c x =
      ∑ d, (traffic L q h d c x - traffic L q h d c (x-leg c h d)) := by
  simp only [stream,← sum_sub_distrib,line_diff,leg]

theorem curl_erase (L : Lights) (q : Field) (h : Move) (x : P) :
    curl (erase L q h) x = q x - advance L q h x := by
  have he :
      ∑ d, pin L q h (x-h.toP d) d = ∑ d, pin L q h (x+h.toP d) (opp d) := by
    let o : Equiv.Perm Dir := ⟨opp,opp,opp_opp,opp_opp⟩
    refine Fintype.sum_equiv o _ _ fun d => ?_
    change _ = pin _ _ _ (x+h.toP (opp d)) (opp (opp d))
    rw [opp_opp,Move.opposite,sub_eq_add_neg]
  have hs := congrArg₂ (· + ·) (divergence L q h false x) (divergence L q h true x)
  rw [← sum_add_distrib] at hs
  simp only [traffic_diff,sum_sub_distrib,he] at hs
  simp only [curl,erase,ite_true,Bool.false_eq_true,ite_false,advance,sum_sub_distrib]
  linarith only [hs]

theorem Reflected.erase_eq (u : Reflected b a L M q p) (h : Move) (c : Bool) (x : P) :
    erase L q h c x = modSign b c * erase M p h c (onEdge b c a x) := by
  cases c <;> simp only [erase,ite_true,ite_false,Bool.false_eq_true,u.stream_eq,
    Bool.not_false,Bool.not_true,mul_neg]

theorem pin_bound (L : Lights) (h : Move) (d : Dir) (x : P)
    (hh : ∀ z, |q z| ≤ 2) : |pin L q h x d| ≤ 2 := by
  have := (abs_le.mp (hh x)).2
  rw [abs_le,pin]; split <;> omega

theorem stream_bound (L : Lights) (hh : h.Fits r) (u : ∀ z, |q z| ≤ 2) (b : Bool) (x : P) :
    |stream L q h b x| ≤ 8*(r:ℤ) := by
  unfold stream
  have he (d : Dir) := line_bound b (signAt b d) (sizeAt b h) (traffic L q h d b) x
    (fun _ => pin_bound _ _ _ _ u)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun d _ => he d).trans ?_)
  simp only [sum_const,card_univ,show Fintype.card Dir = 4 by decide,nsmul_eq_mul]
  have := sizeAt_le b hh
  omega

theorem erase_bound (L : Lights) (hh : h.Fits r) (u : ∀ z, |q z| ≤ 2) (b : Bool) (x : P) :
    |erase L q h b x| ≤ 8*(r:ℤ) := by
  have hm := stream_bound L hh u (!b) x
  cases b <;> simpa [erase] using hm


end Vortex

end Sheet
end Half
