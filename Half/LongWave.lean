module

public import Half.Thermodynamic
public import Half.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordered limit exists at every fixed temperature. The two stiffnesses are strictly separated at zero mass. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Clock

open Matrix

variable {n p k : ℕ} {c : ℝ}


variable {q r b : ℝ}

def planeF (b q : ℝ) := Wave.value (b/2) q
def tr (b : ℝ) := sInf (planeF b '' Set.Ioo 0 Real.pi)

theorem nonzero_limit (hb : 0 < b) (hq : q ∈ Set.Ioo 0 Real.pi)
    {ν : ℕ → ℕ} {f : ℕ → ℝ} (hv : Tendsto ν atTop atTop) (hf : Tendsto f atTop (𝓝 q))
    (ha : ∀ᶠ i in atTop, Wave.allowed (ν i) (f i)) :
    Tendsto (fun i => F b (ν i) (f i)) atTop (𝓝 (planeF b q)) :=
  Wave.arbitrary (by positivity) hq hv hf ha

theorem F_bounds_plane (hb : 0 < b) (hq : q ∈ Set.Ioo 0 Real.pi) :
    0 ≤ planeF b q ∧ planeF b q ≤ b/2 := by
  have hx := nonzero_limit hb hq tendsto_id (Wave.pick_limit q)
    (Eventually.of_forall (Wave.pick_allowed q))
  exact ⟨ge_of_tendsto hx (Eventually.of_forall fun _ => (F_bounds hb.le ..).1),
    le_of_tendsto hx (Eventually.of_forall fun _ => (F_bounds hb.le ..).2)⟩

theorem ev_cofinal : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
  tendsto_atTop_mono (fun j => by simpa only [id_eq] using
    (show j ≤ 2*j by omega)) tendsto_id

theorem later_lt {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 q)) (hg : Tendsto g atTop (𝓝 r))
    (h : q < r) : ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨a,ha,hb⟩ := exists_between h
  filter_upwards [hf.eventually_lt_const ha,hg.eventually_const_lt hb] with i h₁ h₂
  exact h₁.trans h₂

theorem plane_order (hb : 0 < b) : MonotoneOn (planeF b) (Set.Ioo 0 Real.pi) := by
  intro q hq r hr h
  rcases h.eq_or_lt with hh|hh
  · rw [hh]
  have hx (z : ℝ) (hz : z ∈ Set.Ioo 0 Real.pi) :=
    nonzero_limit hb hz ev_cofinal ((Wave.pick_limit z).comp ev_cofinal)
      (Eventually.of_forall fun i => Wave.pick_allowed z (2*i))
  refine le_of_tendsto_of_tendsto (hx q hq) (hx r hr) ?_
  filter_upwards [ev_cofinal.eventually (Wave.near hq (Wave.pick_limit q)),
    ev_cofinal.eventually (Wave.near hr (Wave.pick_limit r)),
    ev_cofinal.eventually (later_lt
      (Wave.pick_limit q) (Wave.pick_limit r) hh)] with j h₁ h₂ h₃
  exact Wave.order (by positivity) ((even_two_mul j).add (by decide : Even 4))
    (Wave.pick_allowed q _) (Wave.pick_allowed r _) h₁ h₂ h₃.le

theorem frequencies (b : ℝ) : (planeF b '' Set.Ioo 0 Real.pi).Nonempty :=
  (Set.nonempty_Ioo.mpr Real.pi_pos).image _

theorem tr_bounds (hb : 0 < b) : 0 ≤ tr b ∧ tr b ≤ b/2 := by
  have he (x) (hx : x ∈ planeF b '' Set.Ioo 0 Real.pi) : 0 ≤ x ∧ x ≤ b/2 := by
    obtain ⟨_,hq,rfl⟩ := hx
    exact F_bounds_plane hb hq
  obtain ⟨x,hx⟩ := frequencies b
  have hl (y) (hy : y ∈ planeF b '' Set.Ioo 0 Real.pi) := (he y hy).1
  exact ⟨le_csInf (frequencies b) hl,(csInf_le (show BddBelow _ from ⟨0,fun _ hy => hl _ hy⟩)
    hx).trans (he x hx).2⟩

theorem ordered_limit (hb : 0 < b) : Tendsto (planeF b) (𝓝[>] 0) (𝓝 (tr b)) := by
  have h : BddBelow (planeF b '' Set.Ioo 0 Real.pi) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,hx,rfl⟩
    exact (F_bounds_plane hb hx).1
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with y hy
    exact hx.trans_le (csInf_le h (Set.mem_image_of_mem _ hy))
  intro x hx
  obtain ⟨_,⟨q,hq,rfl⟩,hq'⟩ := exists_lt_of_csInf_lt (frequencies b) hx
  filter_upwards [Ioo_mem_nhdsGT hq.1] with y hy
  exact (plane_order hb ⟨hy.1,hy.2.trans hq.2⟩ hq hy.2.le).trans_lt hq'

theorem separation (hb : 0 < b) (hz : μ b = 0) (i : Bool) :
    limsup (fun j : ℕ => stiff b (2*j) i) atTop < tr b := by
  obtain ⟨ε,hε,he⟩ := strict_lowest hb hz i
  suffices limsup (fun j : ℕ => stiff b (2*j) i) atTop + ε ≤ tr b by linarith
  refine le_csInf (frequencies b) ?_
  rintro _ ⟨q,hq,rfl⟩
  have h₁ := (Wave.pick_limit q).comp ev_cofinal
  have h₂ := nonzero_limit hb hq ev_cofinal h₁
    (Eventually.of_forall fun j => Wave.pick_allowed q (2*j))
  have hu : Tendsto (fun j : ℕ => first (2*j)) atTop (𝓝 0) :=
    even_size_top.const_div_atTop _
  have hh : (fun j : ℕ => stiff b (2*j) i) ≤ᶠ[atTop]
      (fun j => F b (2*j) (Wave.pick q (2*j)) - ε) := by
    filter_upwards [he,Wave.near hq h₁,later_lt hu h₁ hq.1]
      with j hj hq' hj'
    apply le_sub_iff_add_le.mpr
    exact hj.trans (Wave.order (by positivity) ((even_two_mul j).add (by decide : Even 4))
      (Wave.first_allowed _) (Wave.pick_allowed q _) ⟨first_pos _,hj'.trans hq'.2⟩ hq' hj'.le)
  have hl := isBoundedUnder_of_eventually_ge (u := fun j : ℕ => stiff b (2*j) i)
    (f := atTop) (Eventually.of_forall fun j => (all_test hb hz _ i).le)
  have ht := h₂.sub_const ε
  exact le_sub_iff_add_le.mp ((limsup_le_limsup hh hl.isCoboundedUnder_le
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq)


end Clock
end Half
