module

public import Half.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-clock translation symmetry and the linear term against complementary flux. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}

variable {l b : ℕ}

def moveBy (p k : ℕ) (x : Coord n) : Equiv.Perm (Web n p k) :=
  let e : Equiv.Perm (Edge n p) := ((Equiv.addLeft x).prodCongr (Equiv.refl _)).prodCongr
    (Equiv.refl Bool)
  e.symm.arrowCongr (Equiv.refl _)

theorem moved (x : Coord n) (a : Web n p k) : weight c (moveBy p k x a) = weight c a := by
  let e := (Equiv.addLeft x).prodCongr (Equiv.refl (Coord p))
  rw [weight,weight]
  congr 1
  · exact Equiv.prod_comp (e.prodCongr (Equiv.refl Bool)) (fun i => price c (a i))
  refine Fintype.prod_equiv e _ _ fun z => ?_
  rcases z with ⟨i,j⟩
  change site (a ((x+(i-1),j),false)) _ _ _ = site (a ((x+i-1,j),false)) _ _ _
  rw [← add_sub_assoc]
  rfl

theorem average_shift (x : Coord n) (F : Web n p k → ℝ) :
    avg c n p k (fun a => F (moveBy p k x a)) = avg c n p k F := by
  rw [avg_def,avg_def,total,total]
  congr 1
  exact Fintype.sum_equiv (moveBy p k x) _ _ fun a => by rw [moved]

theorem wind_shift (x : Coord n) (a : Web n p k) :
    winding (moveBy p k x a) = winding a :=
  Equiv.sum_comp (Equiv.addLeft x) (fun z => rod (vRoll a z))

theorem row_wind (c : ℝ) (n p k : ℕ) (i : ℕ) :
    avg c n p k (fun a => row a i * winding a) =
      avg c n p k (fun a => winding a ^ 2) / side n := by
  have he (j : Coord n) : avg c n p k (fun a => rod (vRoll a j) * winding a) =
      avg c n p k (fun a => row a i * winding a) := by
    rw [← average_shift (j - (i:Coord n)) (fun a : Web n p k => row a i * winding a)]
    simp only [wind_shift]
    change _ = avg c n p k (fun a => rod (vRoll a (j-(i:Coord n)+i)) * winding a)
    rw [sub_add_cancel]
  rw [eq_div_iff (side_pos n).ne']
  have hh (a : Web n p k) : winding a ^ 2 = ∑ j, rod (vRoll a j) * winding a := by
    rw [← Finset.sum_mul,sq]; rfl
  simp only [hh,avg_sum,he,sum_const,card_univ,Coord,ZMod.card,nsmul_eq_mul]
  exact mul_comm ..

theorem band_wind (h : b+l ≤ side n) (c : ℝ) (p k : ℕ) :
    avg c n p k (fun a => band b l a * winding a) =
      ((l:ℝ) / side n) * avg c n p k (fun a => winding a ^ 2) := by
  simp only [band_range h,Finset.sum_mul,avg_sum,row_wind,sum_const,card_range,nsmul_eq_mul]
  ring

theorem paired_sum (a : Web n p k) (u v : ℕ) (h : 2*u+2*v ≤ side n) :
    band (2*u) (2*v) a = ∑ i ∈ range v, band (2*(u+i)) 2 a := by
  induction v with
  | zero => simp [band,clip,sumRod]
  | succ v ih =>
    rw [Nat.mul_succ,band_add (by omega),ih (by omega),sum_range_succ,Nat.mul_add]

theorem core (hc : 0 ≤ c) (hn : Even (side n)) (hl : Even l)
    (hw : 3*l ≤ side n) (p k : ℕ) :
    ((l:ℝ) / side n) * avg c n p k (fun a => winding a ^ 2) ≤
      avg c n p k (fun a => band l l a * band 0 (3*l) a) := by
  let s := side n - 3*l
  have he : 3*l+s = side n := Nat.add_sub_of_le hw
  have hh (a : Web n p k) : winding a = band 0 (3*l) a + band (3*l) s a := by
    have hh := band_add (show 0+(3*l+s) ≤ side n by omega) a
    simpa only [he,Nat.zero_add,band_all] using hh
  have hneg : avg c n p k (fun a => band l l a * band (3*l) s a) ≤ 0 := by
    obtain ⟨j,hj⟩ := hl
    obtain ⟨m,hm⟩ : Even s := by obtain ⟨m,hm⟩ := hn; exact ⟨m-3*j,by omega⟩
    have ht (a : Web n p k) :
        band l l a * band (3*l) s a =
          ∑ i ∈ range j, ∑ r ∈ range m, band (2*(j+i)) 2 a * band (2*(3*j+r)) 2 a := by
      have hx := paired_sum a j j (by omega)
      have hy := paired_sum a (3*j) m (by omega)
      rw [show 2*j = l by omega] at hx
      rw [show 2*(3*j) = 3*l by omega,show 2*m = s by omega] at hy
      rw [hx,hy,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [ht,avg_sum]
    apply sum_nonpos
    intro i hi
    apply sum_nonpos
    intro r hr
    rw [mem_range] at hi hr
    exact band_neg hc _ _ _ hn (by decide) (by omega) (by omega) _ _
  rw [← band_wind (show l+l ≤ side n by omega)]
  simp_rw [hh,mul_add,avg_add]
  exact add_le_of_nonpos_right hneg

end Clock
end Half
