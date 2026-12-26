module

public import Half.Taper
public import Half.Crowd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Choose clean annuli on separated dyadic scales around each uncrowded site. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable [NeZero a] [NeZero m] [NeZero l] {w v : ℕ} [NeZero w] [NeZero v]

set_option synthInstance.maxSize 512


set_option exponentiation.threshold 5000

variable {ρ C D B : ℝ} {hr : Ready ρ a}


variable {ι : Type} [Fintype ι] {f : ι → Sites m l} {i u : Sites m l}


def rank (d : Band n) := n/2+8*d.val
def size (d : Band n) : ℕ := 2^(rank d)

theorem rank_range (h : Big n) (d : Band n) :
    0 < rank d ∧ n/2 ≤ rank d ∧ rank d ≤ n := by
  have he : d.val < n/32 := d.isLt
  unfold rank; unfold Big at h
  omega

theorem size_pos (d : Band n) : 0 < size d := by unfold size; positivity

theorem sizes (h : Big n) (d : Band n) :
    2^(n/2) ≤ size d ∧ size d ≤ 2^n :=
  ⟨Nat.pow_le_pow_right (by decide) (rank_range h d).2.1,
    Nat.pow_le_pow_right (by decide) (rank_range h d).2.2⟩

theorem separate_sizes (h : Big n) {d e : Band n} (hd : d < e) :
    8*size d + gapSize (lag n) < size e := by
  have he : rank d + 8 ≤ rank e := by change d.val < e.val at hd; unfold rank; omega
  have hh := Nat.pow_le_pow_right (n:=2) (by decide) he
  rw [pow_add] at hh
  have hg := (lag_small h).trans (sizes h d).1
  have hp := size_pos d
  unfold size at *
  omega

def dirty (d : Band n) (i : Sites m l) (z : Photo a K m l) :=
  ∃ u, size d < rad u i ∧ rad u i ≤ 8*size d ∧ active (lag n) u z

def freeBands (n : ℕ) (i : Sites m l) (z : Photo a K m l) :=
  univ.filter fun d : Band n => ¬dirty d i z

theorem enough_bands (h : Big n) (z : Photo a K m l) (hc : ¬crowded n i z) :
    (n:ℝ)/100 ≤ (freeBands n i z).card := by
  let T := univ.filter fun d : Band n => dirty d i z
  have ht : T.card < Count := by
    by_contra! he
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (α:=Fin Count) (β:=↥T) (by rw [Fintype.card_fin,Fintype.card_coe]; exact he)
    have ha (j) : dirty (g j).val i z := (mem_filter.mp (g j).prop).2
    unfold dirty at ha
    choose G hg hu hv using ha
    apply hc
    refine ⟨G,?_,fun j => ⟨rad_le.mp (by have := (sizes h (g j).val).2; have := hu j; omega),hv j⟩⟩
    have hz (p q) (hx : Within (gapSize (lag n)) (G p) (G q)) : ¬(g p).val < (g q).val := by
      intro hp
      have hs := separate_sizes h hp
      have ht := near_bound (v':=i) _ _ hx.symm
      have := hg q; have := hu p
      omega
    exact fun p q hx => g.injective (Subtype.ext (le_antisymm
      (le_of_not_gt (hz q p hx.symm)) (le_of_not_gt (hz p q hx))))
  have hu : T.card + (freeBands n i z).card = n/32 := by
    rw [← Fintype.card_fin (n/32),← card_univ]
    exact card_filter_add_card_filter_not _
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<100)]
  exact_mod_cast (show n ≤ (freeBands n i z).card * 100 by unfold Count at ht; unfold Big at h; omega)


end Vortex

end Sheet
end Half
