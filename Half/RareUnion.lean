module

public import Half.Spread
public import Half.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Union bounds for choosing a class or a witness at every centre. No independence between classes is assumed. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase
variable {m l a K k n j r s t : ℕ} {x y z : P} {b c : Bool}


variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Fintype Ω]
  {C D ρ : ℝ} {p : Mass Ω} {f : ι → Sites m l} {A : Sites m l → Ω → Prop}

set_option synthInstance.maxSize 512


variable {B : Sites m l → Ω → Prop} {d e : ℝ}

theorem card_fun {T : Type} [Fintype T] (ι : Type) [Fintype ι]
    (h : (Fintype.card T:ℝ) ≤ Real.exp d) :
    (Fintype.card (ι → T):ℝ) ≤ Real.exp (d * Fintype.card ι) := by
  rw [Fintype.card_fun,Nat.cast_pow,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

theorem select {T : Type} [Fintype T] (p : Mass Ω)
    (u : (Fintype.card T:ℝ) ≤ Real.exp d)
    (A : Ω → Prop) (H : (ι → T) → Ω → Prop)
    (he : ∀ z, A z → ∃ g, H g z)
    (hv : ∀ g, p.chance (H g) ≤ Real.exp (C-D*Fintype.card ι))
    (h : e + d ≤ D) : p.chance A ≤ Real.exp (C-e*Fintype.card ι) := by
  refine (p.union_bound A H he hv (card_fun ι u)).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]

theorem Rare.relax (u : Rare p A r C D) (he : d ≤ D)
    (h : ∀ i z, B i z → A i z) : Rare p B r C d := by
  intro ι _ f hf
  refine le_trans (p.chance_le (B:=fun z => ∀ i, A (f i) z) (fun z hz i => h _ z (hz _))) ?_
  exact (u f hf).trans (Real.exp_le_exp.mpr (by gcongr))

theorem Rare.or (u : Rare p A r C D) (v : Rare p B r C D)
    (hd : 0 ≤ D) (he : d+1 ≤ D/2) :
    Rare p (fun i z => A i z ∨ B i z) r C d := by
  intro ι _ f hf
  classical
  let H (s : Finset ι) (z : Ω) := (∀ i ∈ s, A (f i) z) ∧ (∀ i ∈ sᶜ, B (f i) z)
  have hc : (Fintype.card (Finset ι):ℝ) ≤ Real.exp (Fintype.card ι) := by
    rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
    simpa only [mul_one,Real.exp_nat_mul] using
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith [Real.add_one_le_exp 1] :
        (2:ℝ) ≤ Real.exp 1) (Fintype.card ι)).trans_eq (Real.exp_nat_mul 1 _).symm
  have ht (s : Finset ι) : p.chance (H s) ≤ Real.exp (C-D/2*Fintype.card ι) := by
    have hh : (s.card:ℝ) + sᶜ.card = Fintype.card ι := by exact_mod_cast card_add_card_compl s
    rcases le_total (sᶜ.card:ℝ) s.card with h|h
    · refine ((p.chance_le (fun _ hz => hz.1)).trans (u.subset f hf s)).trans
        (Real.exp_le_exp.mpr ?_)
      linarith [mul_le_mul_of_nonneg_left h hd,congrArg (D * ·) hh]
    refine ((p.chance_le (fun _ hz => hz.2)).trans (v.subset f hf sᶜ)).trans
      (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left h hd,congrArg (D * ·) hh]
  refine (p.union_bound _ H ?_ ht hc).trans (Real.exp_le_exp.mpr ?_)
  · intro z hz
    refine ⟨univ.filter (fun i => A (f i) z),fun _ hi => (mem_filter.mp hi).2,?_⟩
    intro i hi
    exact (hz i).resolve_left (by simpa using hi)
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))]


end Vortex

end Sheet
end Half
