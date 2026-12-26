module

public import Half.Definitions

/-! Further notation for intermediate all-spin estimates. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped Matrix

namespace QXY

variable {n : ℕ}

def average (m n : ℕ) (J β : ℝ) : ℝ :=
  (∑ x : Site n, G m J β x) / (side n : ℝ)^2

def vertical (m : ℕ) (x : Site n) : Op m n :=
  Matrix.diagonal (fun σ : State m n => ((σ x).val : ℝ) - spin m)

def exponential (m : ℕ) (J β : ℝ) (i : Bool) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∀ x : Site n, G m J β x ≤ C * Real.exp (-r * R x)) ∧
    U m n J β i ≤ C * (side n : ℝ)^2 * Real.exp (-r * side n)

def algebraic (m : ℕ) (J β : ℝ) (i : Bool) : Prop :=
  ∃ c C η : ℝ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    (∀ n : ℕ, 2/25 ≤ U m n J β i ∧ ∀ x : Site n,
      c / (1 + (R x : ℝ))^8 ≤ G m J β x ∧ G m J β x ≤ C * (1 + (R x : ℝ))^(-η)) ∧
    Tendsto (fun n => average m n J β) atTop (𝓝 0)

def massivePhase (m : ℕ) (J β : ℝ) (i : Bool) : Prop :=
  0 < mass m J β i ∧ (∀ r, 0 < r → r < mass m J β i → exponential m J β i r) ∧
    Tendsto (fun n => U m n J β i) atTop (𝓝 0)

def criticalPhase (m : ℕ) (J β : ℝ) (i : Bool) : Prop :=
  mass m J β i = 0 ∧ algebraic m J β i

def transition (m : ℕ) (J : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧
    (∀ β, 0 < β → β < u → ∀ i, massivePhase m J β i) ∧
    (∀ i, criticalPhase m J u i) ∧
    (∀ β ≥ v, ∀ i, criticalPhase m J β i) ∧
    (∀ s < v, ∃ β, 0 < β ∧ s < β ∧ β < v ∧ ∀ i, massivePhase m J β i)

def ModelFaithfulness : Prop :=
  (∀ m : ℕ, 0 < spin m ∧ 2 * spin m = (m : ℝ) + 1) ∧
  ∀ m n : ℕ, Nonempty (State m n) ∧ Fintype.card (Site n) = side n ^ 2 ∧
    Fintype.card (Bond n) = 2 * side n ^ 2 ∧ Fintype.card (State m n) = (m+2)^(side n ^ 2) ∧
    (∀ e : Bond n, tip e ≠ e.1) ∧
    (∀ e f : Bond n, e.1 = f.1 → tip e = tip f → e = f) ∧
    (∀ e f : Bond n, e.1 = tip f → tip e ≠ f.1) ∧
    (∀ x y : Site n, x ≠ y → lower m x * raise m y = raise m y * lower m x) ∧
    (∀ x : Site n,
      vertical m x * raise m x - raise m x * vertical m x = raise m x ∧
      raise m x * lower m x - lower m x * raise m x = (2:ℝ) • vertical m x ∧
      (vertical m x)^2 + (1/2:ℝ) • (raise m x * lower m x + lower m x * raise m x) =
        (spin m * (spin m + 1)) • (1 : Op m n)) ∧
    ∀ J : ℝ, 0 < J → (H m n J).IsSymm ∧ H m n J ≠ 0 ∧
      H m n J = (-J) • ∑ e : Bond n, (pair m (tip e) e.1 + pair m e.1 (tip e))

section
local instance realAction : ContinuousSMul ℝ ℝ := ⟨continuous_mul⟩

def ThermalResponse : Prop :=
  ∀ (m n : ℕ) (J β : ℝ), 0 < J → 0 < β → ∀ i : Bool,
    0 < Z m n J β ∧ ((m:ℝ)+2)^(side n^2) ≤ Z m n J β ∧
    (∀ x : Site n, 0 < G m J β x) ∧
    (∀ θ, (twistedH m n J i θ).IsHermitian ∧
      (twistedZ m n J β i θ : ℂ) = (NormedSpace.exp ((-(β:ℂ)) • twistedH m n J i θ)).trace ∧
      0 < twistedZ m n J β i θ ∧ twistedZ m n J β i θ ≤ Z m n J β ∧
      twistedZ m n J β i (-θ) = twistedZ m n J β i θ) ∧
    twistedZ m n J β i 0 = Z m n J β ∧ Function.Periodic (twistedZ m n J β i) (2*Real.pi) ∧
    Differentiable ℝ (fun θ => Real.log (twistedZ m n J β i θ)) ∧
    HasDerivAt (fun θ => Real.log (twistedZ m n J β i θ)) 0 0 ∧
    HasDerivAt (deriv fun θ => Real.log (twistedZ m n J β i θ)) (-U m n J β i) 0 ∧
    0 < D m n J β i ∧ D m n J β i < 1 ∧ D m n J β i ≤ U m n J β i

end

def MassCriterion : Prop :=
  isThreshold alpha ∧ (∀ a, isThreshold a → a = alpha) ∧
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β → ∀ i : Bool,
    0 ≤ mass m J β i ∧ (∀ j, mass m J β i = mass m J β j) ∧
    BddAbove (Set.range (boxRate m J β i)) ∧
    (∀ r, r < mass m J β i ↔ ∃ k, D m (2*k) J β i < alpha * Real.exp (-r * side (2*k))) ∧
    (mass m J β i = 0 ↔ ∀ k, alpha ≤ D m (2*k) J β i) ∧
    IsOpen {t | 0 < t ∧ 0 < mass m J t i} ∧
    rateLimit (fun n => D m n J β i) (mass m J β i) ∧
    rateLimit (fun n => U m n J β i) (mass m J β i)

def AllSpinDichotomy : Prop :=
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β → ∀ i : Bool,
    (massivePhase m J β i ∨ criticalPhase m J β i) ∧
    ¬ (massivePhase m J β i ∧ criticalPhase m J β i) ∧
    (massivePhase m J β i ↔ ∃ k, D m (2*k) J β i < alpha) ∧
    (massivePhase m J β i ↔ Tendsto (fun n => U m n J β i) atTop (𝓝 0)) ∧
    (massivePhase m J β i ↔ ∃ r, 0 < r ∧ exponential m J β i r) ∧
    (criticalPhase m J β i ↔ algebraic m J β i) ∧
    (criticalPhase m J β i → (∀ k, alpha ≤ U m (2*k) J β i) ∧ (∀ n, 2/25 < U m n J β i))

def PowerLaw : Prop :=
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β →
    (∀ (n : ℕ) (x : Site n), G m J β x ≤ (spin m + 1/2)^2 *
      (1 + ((rad x.1 + rad x.2 : ℕ) : ℝ)) ^ (-(1/(128*(1+β*J*(spin m + 1/2)^2)) : ℝ))) ∧
    Tendsto (fun n => average m n J β) atTop (𝓝 0)

def HotRegion : Prop :=
  ∀ (m : ℕ) (J β : ℝ), 0 < J → 0 < β → β * J * (spin m + 1/2)^2 ≤ 1/32 →
    (∀ i, massivePhase m J β i) ∧ ∀ n : ℕ,
      (∀ x : Site n, G m J β x ≤ 2*(spin m + 1/2)^2 * (1/2:ℝ)^R x) ∧
      (∀ i, U m n J β i ≤ 16*(side n : ℝ)^2 * (1/2:ℝ)^side n)

def BKTTransition : Prop :=
  (∃ m : ℕ, ∀ J : ℝ, 0 < J → transition m J) ∧
  ∀ m : ℕ, 196 ≤ spin m → ∀ J : ℝ, 0 < J → transition m J ∧
    ∀ β : ℝ, (13 ≤ β*J ∨ 500 ≤ spin m ∧ 8/5 ≤ β*J ∨ 700 ≤ spin m ∧ 1 ≤ β*J) →
      ∀ i, criticalPhase m J β i

end QXY
