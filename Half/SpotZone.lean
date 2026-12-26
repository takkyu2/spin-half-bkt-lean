module

public import Half.Spot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Placement and separation of two bounded probes in a strip of width 4d. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


open Mix

namespace Spot

variable {d a : ℕ} {q r : Spot}

def near (d a : ℕ) (q : Spot) := d ≤ q.x ∧ q.x < d+a ∧ d ≤ q.y ∧ q.y < d+a

theorem near.fit (h : near d a q) (h₀ : a < d) : q.x + 1 < 2*d := by
  unfold near at h
  omega

theorem tip (q : Spot) (n p : ℕ) (b : Bool) :
    gridNet n p (q.edge n p) b =
    (↑(q.x + if b && !q.i then 1 else 0 : ℕ),↑(q.y + if b && q.i then 1 else 0 : ℕ)) := by
  cases b <;> cases h : q.i <;> simp [gridNet,edge,rectTip,h]

theorem inside_one (h : near d a q) (h₀ : a < d) (hn : side n = 4*d) (hp : side n ≤ side p) :
    inside d a (q.test n p) := by
  intro e he b
  have he' : e = q.edge n p := by by_contra hh; simp [test,hh] at he
  rw [he',tip]
  have hh {x : ℕ} (hx : d ≤ x) (hy : x ≤ d+a) : rad ((x:Coord p) - (d:Coord p)) ≤ a := by
    rw [← Nat.cast_sub hx,rad,ZMod.val_natCast_of_lt (by omega)]
    omega
  unfold near at h
  simp only [R,place,hub,Prod.fst_sub,Prod.snd_sub]
  rw [ZMod.val_natCast_of_lt (by split <;> omega)]
  apply max_le <;> apply hh <;> split <;> omega

theorem outside_one (h : near d a q) (h₀ : a < d) (hn : side n = 4*d) (hp : side n ≤ side p) :
    beyond d ((q.mir (2*d)).test n p) := by
  intro e he b
  have he' : e = (q.mir (2*d)).edge n p := by by_contra hh; simp [test,hh] at he
  rw [he',tip]
  unfold near at h
  have hx : 2*d ≤ (q.mir (2*d)).x ∧ (q.mir (2*d)).x + 1 < side n := by
    simp only [mir]; split <;> omega
  apply le_max_of_le_left
  simp only [place,hub,Prod.fst_sub]
  rw [ZMod.val_natCast_of_lt (by split <;> omega)]
  apply radial_ge (by omega) <;> split <;> omega

theorem via_one {e : Edge n p} (h : (q.test n p + r.test n p) e ≠ 0) :
    q.test n p e ≠ 0 ∨ r.test n p e ≠ 0 := by
  by_contra! hh; simp [hh.1,hh.2] at h

theorem fee_pair (q r : Spot) (n p : ℕ) :
    toll (q.test n p + r.test n p) ≤ 4 := by
  have hh (s : Spot) : ∑ e : Edge n p, (if e = s.edge n p then (2:ℝ) else 0) = 2 := by simp
  have hx := congrArg₂ (·+·) (hh q) (hh r)
  rw [← sum_add_distrib,show (2:ℝ)+2 = 4 by norm_num] at hx
  rw [← hx]
  refine sum_le_sum fun e _ => ?_
  simp only [Pi.add_apply,test]
  split_ifs <;> norm_num at *

theorem separated (hc : 0 ≤ c) (h : near d a q) (h' : near d a r) (h₀ : a < d)
    (hn : side n = 4*d) (hp : side n ≤ side p) :
    let φ := q.test n p + r.test n p
    let ψ := (q.mir (2*d)).test n p + (r.mir (2*d)).test n p
    |ch c (gridNet n p) (φ+ψ) - ch c (gridNet n p) φ * ch c (gridNet n p) ψ| ≤
      fee c a * (d:ℝ) ^ (-exponent 0 1 c) := by
  dsimp only
  apply rectangle hc h₀ (by omega) hp
  · intro e he
    rcases via_one he with ht|ht
    · exact inside_one h h₀ hn hp e ht
    exact inside_one h' h₀ hn hp e ht
  · intro e he
    rcases via_one he with ht|ht
    · exact outside_one h h₀ hn hp e ht
    exact outside_one h' h₀ hn hp e ht
  exact (add_le_add (fee_pair ..) (fee_pair ..)).trans (by norm_num)

end Spot


end Clock
end Half
