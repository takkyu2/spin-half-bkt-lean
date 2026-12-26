module

public import Half.Ribbon
public import Half.RealTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An ordered product of arbitrary column phases, including both adjacent cuts. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


open scoped Matrix

abbrev Tile (p k : ℕ) := Ribbon p k → Ribbon p k → Ribbon p k → ℝ
abbrev CT (p k : ℕ) := Mat (Ribbon p k) ℂ

def tile (c : ℝ) (w : Tile p k) : CT p k :=
  Matrix.of fun s t => ∑ v, (unit c s t v : ℂ) * cis (w s t v)

def back (w : Tile p k) : Tile p k := fun s t v => -w t s (rev p k v)

def line (c : ℝ) (l : ℕ) (W : ℕ → Tile p k) : CT p k :=
  ((List.range l).map fun i => tile c (W i)).prod

def white (p k : ℕ) (c : ℝ) := tile c (0 : Tile p k)

theorem adj (c : ℝ) (w : Tile p k) : (tile c w)ᴴ = tile c (back w) := by
  ext s t
  simp only [conjTranspose_apply,tile,Matrix.of_apply,Complex.star_def,map_sum,map_mul,
    Complex.conj_ofReal,cis_conj,back]
  symm
  exact Fintype.sum_equiv (rev p k) _ _ fun v => by rw [unit_rev c s t v]

theorem blank_star (p k : ℕ) (c : ℝ) : (white p k c)ᴴ = white p k c := by
  rw [white,adj,show back (0:Tile p k) = 0 by funext; simp [back]]

theorem line_blank (p k : ℕ) (c : ℝ) (l : ℕ) :
    line c l (0 : ℕ → Tile p k) = white p k c ^ l := by
  simp [line,white,List.map_const']

theorem line_back (c : ℝ) (l : ℕ) (W : ℕ → Tile p k) :
    (line c l W)ᴴ = line c l (fun x => back (W (l-1-x))) := by
  have h (w : List (CT p k)) : w.prodᴴ = (w.reverse.map (fun A => Aᴴ)).prod := by
    induction w with
    | nil => simp
    | cons A w ih => simp [conjTranspose_mul,ih]
  rw [line,h,line,← List.map_reverse,List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range,
    Function.comp_apply,adj]

theorem line_split (c : ℝ) {l m : ℕ} {U V W : ℕ → Tile p k}
    (h : ∀ i, i < l → W i = U i) (h' : ∀ i, i < m → W (l+i) = V i) :
    line c (l+m) W = line c l U * line c m V := by
  rw [line,line,line,List.range_add,List.map_append,List.map_map,List.prod_append]
  congr 2
  · exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]
  exact List.map_congr_left fun i hi => by simp only [Function.comp_apply,h' i (List.mem_range.mp hi)]

def score (W : ℕ → Tile p k) (a : Web n p k) :=
  ∑ x : Coord n, W x.val (hRoll a (x-1)) (hRoll a x) (vRoll a x)

theorem tile_trace (hc : 0 ≤ c) (n : ℕ) (W : ℕ → Tile p k) :
    (line c (side n) W).trace.re =
      total c n p k (fun a => Real.cos (score W a)) := by
  have he : line c (side n) W = cycleProd (n := n) (fun x => tile c (W x.val)) := by
    rw [line,cycleProd]
    congr 1
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply,zIndex_val]
  have hh : (line c (side n) W).trace = ∑ a : Web n p k, (weight c a : ℂ) * cis (score W a) := by
    rw [he,cycle_trace,← Equiv.sum_comp (rollEquiv n p k).symm,Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    simp only [Matrix.of_apply,tile]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [weight_eq hc,Complex.ofReal_prod,score,cis,Complex.ofReal_sum,Finset.sum_mul,
      Complex.exp_sum,← prod_mul_distrib]
    rfl
  rw [hh]
  simp only [total,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    cis,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]


end Clock
end Half
