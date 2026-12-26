module

public import Half.LayerMoves
public import Half.Scope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Transposing the input instead of requiring a symmetric order for the displacement trials. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Finset

namespace Half

open QXY

namespace Sheet
namespace Vortex


open Phase

variable {x y z a : P} {b c : Bool} {n j k r s : ℕ}

namespace Scene

variable {S T : Scene}


def acrossGrid (S : Scene) : Scene where
  node x := Phase.swap (S.node x.swap)
  light i x := S.light i x.swap

theorem double_swap (S : Scene) : S.acrossGrid.acrossGrid = S := by
  have he : (fun x => Phase.swap (Phase.swap (S.node x))) = S.node := by
    funext x
    refine Prod.ext rfl ?_
    funext b
    change (S.node x).2 (!(!b)) = _
    rw [Bool.not_not]
  simp only [acrossGrid,Prod.swap_swap,he]

theorem Mirror.swap (h : Mirror b a S T) : Mirror (!b) a.swap S.acrossGrid T.acrossGrid := by
  have he (x : P) : (around (!b) a.swap x).swap = around b a x.swap := by
    cases b <;> rfl
  have ht (x : Node) : Phase.swap (Phase.reflect b x) = Phase.reflect (!b) (Phase.swap x) := by
    refine Prod.ext rfl ?_
    funext c
    cases b <;> cases c <;> rfl
  constructor
  · intro x
    change Phase.swap (S.node x.swap) = Phase.reflect _ (Phase.swap (T.node _))
    rw [h.positions,he,ht]
  intro i x
  change S.light i x.swap = T.light i _
  rw [he,h.light]

theorem Same.swap (h : Same S T r x) : Same S.acrossGrid T.acrossGrid r x.swap := by
  intro y hy
  have he := h y.swap (by simpa using hy.swap)
  exact ⟨congrArg Phase.swap he.1,he.2⟩

def sample (k : ℕ) (b : Bool) (S : Scene) : ℝ :=
  if b then S.acrossGrid.layer k true 0 else S.layer k false 0

theorem sample_mirror (h : Mirror false (e false) S T) (k : ℕ) (b : Bool) :
    sample k b S = -sample k b T := by
  have he : Mirror true (e true) S.acrossGrid T.acrossGrid := h.swap
  have hf (d : Bool) : onEdge d d (e d) 0 = 0 := by
    cases d <;> simp [onEdge,around,mir,Prod.ext_iff]
  cases b <;> simp only [sample,ite_true,Bool.false_eq_true,ite_false,h.layer_eq,he.layer_eq,
    hf,modSign,neg_one_mul,Int.cast_neg]

theorem sample_up (h : Mirror true 0 S T) (k : ℕ) (b : Bool) :
    sample k b S = sample k b T := by
  have he : Mirror false 0 S.acrossGrid T.acrossGrid := h.swap
  have hf : onEdge true false 0 0 = 0 := by simp [onEdge,around,mir,Prod.ext_iff]
  have hg : onEdge false true 0 0 = 0 := by simp [onEdge,around,mir,Prod.ext_iff]
  cases b <;> simp [sample,h.layer_eq,he.layer_eq,hf,hg,modSign]

theorem Same.sample_eq (h : Same S T (reach (k+1)) 0) (b : Bool) :
    sample k b S = sample k b T := by
  have he : Same S.acrossGrid T.acrossGrid (reach (k+1)) 0 := h.swap
  unfold sample
  rw [h.layer_eq,he.layer_eq]


end Scene

end Vortex

end Sheet
end Half
