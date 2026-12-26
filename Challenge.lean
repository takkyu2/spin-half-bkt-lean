module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Spin one-half on the square torus, with b = βJ
Side n + 4 ranges over all periods. The ladder coefficient is J/2.
m = 0 in all observables. Both particle numbers at each site are summed over.
The final declarations are the independent problem, never imported by the proof.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped Matrix

namespace QXY

def spin (m : ℕ) : ℝ := (m + 1 : ℝ) / 2
abbrev side (n : ℕ) := n + 4
abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Site (n : ℕ) := Coord n × Coord n
abbrev Bond (n : ℕ) := Site n × Bool
abbrev Arc (n : ℕ) := Bond n × Bool
abbrev State (m n : ℕ) := Site n → Fin (m + 2)
abbrev Op (m n : ℕ) := Matrix (State m n) (State m n) ℝ
abbrev COp (m n : ℕ) := Matrix (State m n) (State m n) ℂ

variable {n : ℕ}

def coord (i : Bool) (x : Site n) : Coord n := if i then x.2 else x.1
def step (i : Bool) : Site n := if i then (0, 1) else (1, 0)
def tip (e : Bond n) : Site n := e.1 + step e.2
def src (a : Arc n) : Site n := if a.2 then tip a.1 else a.1.1
def dst (a : Arc n) : Site n := if a.2 then a.1.1 else tip a.1
def cross (i : Bool) (a : Arc n) : ℤ :=
  if a.1.2 = i ∧ (coord i a.1.1).val + 1 = side n then
    if a.2 then -1 else 1
  else 0

def rad (z : Coord n) : ℕ := min z.val (side n - z.val)
def R (x : Site n) : ℕ := max (rad x.1) (rad x.2)

def raise (m : ℕ) (x : Site n) : Op m n := Matrix.of fun σ τ =>
  if (σ x).val = (τ x).val + 1 ∧ ∀ y, y ≠ x → σ y = τ y
  then Real.sqrt (((τ x).val + 1 : ℝ) * ((m : ℝ) + 1 - (τ x).val))
  else 0

def lower (m : ℕ) (x : Site n) : Op m n := (raise m x)ᵀ
def pair (m : ℕ) (x y : Site n) : Op m n := raise m x * lower m y
def hop (m : ℕ) (a : Arc n) : Op m n := pair m (dst a) (src a)

def H (m n : ℕ) (J : ℝ) : Op m n := (-J) • ∑ a : Arc n, hop m a
def heat (m n : ℕ) (J β : ℝ) := NormedSpace.exp ((-β) • H m n J)
def Z (m n : ℕ) (J β : ℝ) := (heat m n J β).trace
def G (m : ℕ) (J β : ℝ) (x : Site n) : ℝ :=
  (heat m n J β * pair m 0 x).trace / Z m n J β

def twistedH (m n : ℕ) (J : ℝ) (i : Bool) (θ : ℝ) : COp m n :=
  (-(J : ℂ)) • ∑ a : Arc n, Complex.exp (θ * (cross i a : ℂ) * Complex.I) •
    (hop m a).map Complex.ofReal

def twistedZ (m n : ℕ) (J β : ℝ) (i : Bool) (θ : ℝ) : ℝ :=
  (NormedSpace.exp ((-(β : ℂ)) • twistedH m n J i θ)).trace.re

def D (m n : ℕ) (J β : ℝ) (i : Bool) : ℝ :=
  1 - twistedZ m n J β i (Real.pi / 2) / Z m n J β

/-- Dimensionless helicity modulus for the total angle across one seam. -/
def U (m n : ℕ) (J β : ℝ) (i : Bool) : ℝ :=
  -deriv (deriv fun θ => Real.log (twistedZ m n J β i θ)) 0

def isThreshold (a : ℝ) : Prop :=
  7/40 < a ∧ a < 9/50 ∧ (2*(1-a)^2-1)^2 = a*(1-a)^2

def alpha : ℝ := sInf {a | isThreshold a}

def boxRate (m : ℕ) (J β : ℝ) (i : Bool) (k : ℕ) : ℝ :=
  Real.log (alpha / D m (2*k) J β i) / side (2*k)

def mass (m : ℕ) (J β : ℝ) (i : Bool) : ℝ :=
  sSup (Set.range (boxRate m J β i))

def rateLimit (f : ℕ → ℝ) (μ : ℝ) : Prop :=
  Tendsto (fun k => -Real.log (f (2*k)) / side (2*k)) atTop (𝓝 μ)

end QXY

namespace Half
open QXY

open Matrix
open scoped Matrix

variable {n : ℕ}

def spinX (x : Site n) : COp 0 n :=
  (1/2:ℂ) • (raise 0 x + lower 0 x).map Complex.ofReal
def spinY (x : Site n) : COp 0 n :=
  (-Complex.I/2) • (raise 0 x - lower 0 x).map Complex.ofReal
def xy (n : ℕ) (J : ℝ) : COp 0 n :=
  (-(J:ℂ)) • ∑ e : Bond n, (spinX (tip e) * spinX e.1 + spinY (tip e) * spinY e.1)
def occ (x : Site n) : Op 0 n := Matrix.diagonal (fun σ => ((σ x).val : ℝ))

/-- The full thermal trace in units J = 1, with inverse temperature b = β J. -/
def green (b : ℝ) (x : Site n) : ℝ := G 0 (1/2) b x
def twist (b : ℝ) (n : ℕ) (i : Bool) (θ : ℝ) := twistedZ 0 n (1/2) b i θ
def drop (b : ℝ) (n : ℕ) (i : Bool) := 1 - twist b n i (Real.pi/2) / Z 0 n (1/2) b
def stiff (b : ℝ) (n : ℕ) (i : Bool) := -deriv (deriv fun θ => Real.log (twist b n i θ)) 0
def μ (b : ℝ) := mass 0 (1/2) b false
def graphDist (x : Site n) := rad x.1 + rad x.2

def Microscopic : Prop :=
  spin 0 = 1/2 ∧ ∀ n : ℕ, Fintype.card (State 0 n) = 2^(side n^2) ∧
    Fintype.card (Bond n) = 2*side n^2 ∧ (∀ e : Bond n, tip e ≠ e.1) ∧
    (∀ e f : Bond n, e.1 = f.1 → tip e = tip f → e = f) ∧
    (∀ e f : Bond n, e.1 = tip f → tip e ≠ f.1) ∧
    (∀ x : Site n, raise 0 x ^ 2 = 0 ∧ pair 0 x x = occ x ∧
      lower 0 x * raise 0 x + occ x = 1 ∧
      ∀ σ τ : State 0 n, raise 0 x σ τ = if (σ x).val = (τ x).val + 1 ∧
        (∀ y, y ≠ x → σ y = τ y) then 1 else 0) ∧
    (∀ x y : Site n, x ≠ y → lower 0 x * raise 0 y = raise 0 y * lower 0 x) ∧
    ∀ J β : ℝ, 0 < J → 0 < β → β*(J/2) = β*J/2 ∧
      H 0 n (J/2) ≠ 0 ∧ (H 0 n (J/2)).map Complex.ofReal = xy n J ∧
      (∀ x : Site n, (heat 0 n (J/2) β * occ x).trace / Z 0 n (J/2) β = 1/2 ∧
        G 0 (J/2) β x = green (β*J) x) ∧
      (∀ i, twistedZ 0 n (J/2) β i = twist (β*J) n i ∧ U 0 n (J/2) β i = stiff (β*J) n i)

def imagePt (n : ℕ) (z : ℤ × ℤ) : Site n := (z.1,z.2)
def plane (b : ℝ) (z : ℤ × ℤ) := limUnder atTop (fun n => green b (imagePt n z))
def taxicab (z : ℤ × ℤ) := z.1.natAbs + z.2.natAbs
def maxNorm (z : ℤ × ℤ) := max z.1.natAbs z.2.natAbs

namespace Spec

def eta (b : ℝ) : ℝ := 1/(128*(1+b/2))

/-- Peierls phases on the positive bonds. This is the exponent −βH(t). -/
def peierls (b : ℝ) (f : Bond n → ℝ) (t : ℝ) : COp 0 n :=
  ((b/2:ℝ):ℂ) • ∑ a : Arc n, Complex.exp (((if a.2 then -(t*f a.1) else t*f a.1):ℝ) * Complex.I) •
    (hop 0 a).map Complex.ofReal

def probeZ (b : ℝ) (f : Bond n → ℝ) (t : ℝ) :=
  (NormedSpace.exp (peierls b f t)).trace.re

def curvature (b : ℝ) (f : Bond n → ℝ) := -deriv (deriv fun t => Real.log (probeZ b f t)) 0

def verticalField (q : ℝ) (g : ℝ → ℝ) (e : Bond n) : ℝ :=
  if e.2 then g (q * e.1.1.val) / side n else 0

def F (b : ℝ) (n : ℕ) (q : ℝ) :=
  curvature b (verticalField (n:=n) q Real.cos) + curvature b (verticalField (n:=n) q Real.sin)

def allowed (n : ℕ) (q : ℝ) := ∃ d : ℤ, q * side n = d * (2*Real.pi)
def first (n : ℕ) := 2*Real.pi / side n
def planeF (b q : ℝ) := limUnder atTop (fun n => F b n ((⌊q / first n⌋ : ℝ) * first n))
def transverseLimit (b : ℝ) := limUnder (𝓝[>] 0) (planeF b)

def PowerBounds (b : ℝ) : Prop :=
  0 < eta b ∧ (∀ (n : ℕ) (x : Site n), 0 < green b x ∧
    green b x ≤ (1+(graphDist x:ℝ)) ^ (-eta b)) ∧
  (∀ z, Tendsto (fun n => green b (imagePt n z)) atTop (𝓝 (plane b z)) ∧
    0 < plane b z ∧ plane b z ≤ (1+(taxicab z:ℝ)) ^ (-eta b)) ∧
  Tendsto (fun n => (∑ x : Site n, green b x) / (side n : ℝ)^2) atTop (𝓝 0)

def Short (b : ℝ) : Prop :=
  0 < μ b ∧ (∀ i, Tendsto (fun n => stiff b n i) atTop (𝓝 0)) ∧
  ∀ r, 0 < r → r < μ b → ∃ C : ℝ, 0 < C ∧
    (∀ z, plane b z ≤ C * Real.exp (-r * maxNorm z)) ∧
    ∀ n, (∀ x : Site n, green b x ≤ C * Real.exp (-r * R x)) ∧
      ∀ i, stiff b n i ≤ C * (side n : ℝ)^2 * Real.exp (-r * side n)

def Algebraic (b : ℝ) : Prop :=
  μ b = 0 ∧ PowerBounds b ∧
  (∃ c : ℝ, 0 < c ∧ (∀ (n : ℕ) (x : Site n), c / ((graphDist x:ℝ)+1) ≤ green b x) ∧
    ∀ z, c / ((taxicab z:ℝ)+1) ≤ plane b z) ∧
  (∀ k i, 7/40 < alpha ∧ alpha < 897/5000 ∧
    897/5000 < drop b (2*k) i ∧ drop b (2*k) i ≤ stiff b (2*k) i) ∧
  ∀ n i, 2/25 < stiff b n i ∧ 91/1000 < stiff b n i

def Criterion (b : ℝ) : Prop :=
  0 ≤ μ b ∧ (∀ k : ℕ, 0 < plane b (k,0)) ∧
  Tendsto (fun k : ℕ => -Real.log (plane b (k,0)) / k) atTop (𝓝 (μ b)) ∧
  ∀ i, BddAbove (Set.range (boxRate 0 (1/2) b i)) ∧
    (∀ r, r < μ b ↔ ∃ k, drop b (2*k) i < alpha * Real.exp (-r * side (2*k))) ∧
    (μ b = 0 ↔ ∀ k, alpha ≤ drop b (2*k) i) ∧
    rateLimit (fun n => drop b n i) (μ b) ∧ rateLimit (fun n => stiff b n i) (μ b)

def Edges : Prop :=
  ∃ u v : ℝ, 897/2500 < u ∧ u ≤ v ∧ v ≤ 2^3502 ∧
    (∀ b, 0 < b → b < u → Short b) ∧ Algebraic u ∧ (∀ b ≥ v, Algebraic b) ∧
    (∀ s < v, ∃ b, 0 < b ∧ s < b ∧ b < v ∧ Short b)

def Thermal (b : ℝ) : Prop :=
  ∀ n, 0 < Z 0 n (1/2) b ∧
    (∀ i, twist b n i 0 = Z 0 n (1/2) b ∧
      (∀ θ, (twistedH 0 n (1/2) i θ).IsHermitian ∧ 0 < twist b n i θ ∧
        (twist b n i θ : ℂ) = (NormedSpace.exp ((-(b:ℂ)) • twistedH 0 n (1/2) i θ)).trace) ∧
      HasDerivAt (fun θ => Real.log (twist b n i θ)) 0 0 ∧
      HasDerivAt (deriv fun θ => Real.log (twist b n i θ)) (-stiff b n i) 0 ∧
      0 < drop b n i ∧ drop b n i < 1 ∧ drop b n i ≤ stiff b n i ∧ stiff b n i ≤ b/2) ∧
    (∀ f : Bond n → ℝ, probeZ b f 0 = Z 0 n (1/2) b ∧
      (∀ t, (peierls b f t).IsHermitian ∧ 0 < probeZ b f t ∧
        (probeZ b f t : ℂ) = (NormedSpace.exp (peierls b f t)).trace) ∧
      HasDerivAt (fun t => Real.log (probeZ b f t)) 0 0 ∧
      HasDerivAt (deriv fun t => Real.log (probeZ b f t)) (-curvature b f) 0) ∧
    (∀ i, F b n 0 = stiff b n i) ∧ ∀ q, 0 ≤ F b n q ∧ F b n q ≤ b/2

def Ordered (b : ℝ) : Prop :=
  (∀ q ∈ Set.Ioo 0 Real.pi, (∃ f : ℕ → ℝ, (∀ n, allowed n (f n)) ∧ Tendsto f atTop (𝓝 q)) ∧
    ∀ (ν : ℕ → ℕ) (f : ℕ → ℝ), Tendsto ν atTop atTop → Tendsto f atTop (𝓝 q) →
      (∀ᶠ j in atTop, allowed (ν j) (f j)) →
      Tendsto (fun j => F b (ν j) (f j)) atTop (𝓝 (planeF b q))) ∧
  MonotoneOn (planeF b) (Set.Ioo 0 Real.pi) ∧
  Tendsto (planeF b) (𝓝[>] 0) (𝓝 (transverseLimit b)) ∧ 0 ≤ transverseLimit b ∧ transverseLimit b ≤ b/2

def Split (b : ℝ) : Prop :=
  Ordered b ∧ ∀ i, 0 < liminf (fun j : ℕ => stiff b (2*j) i) atTop ∧
    liminf (fun j : ℕ => stiff b (2*j) i) atTop ≤ limsup (fun j : ℕ => stiff b (2*j) i) atTop ∧
    limsup (fun j : ℕ => stiff b (2*j) i) atTop < transverseLimit b ∧
    0 < liminf (fun j : ℕ => F b (2*j) (first (2*j)) - stiff b (2*j) i) atTop

def c₀ : ℝ := 1/(8*10^175)
def Quantitative (b : ℝ) : Prop :=
  0 < (1:ℝ)/2^620 ∧ 1/2^620 ≤ c₀ ∧ c₀ < transverseLimit b / b ∧ 0 < Real.log b / 5 ∧
  ∀ i, c₀ ≤ liminf (fun j : ℕ => stiff b (2*j) i / b) atTop ∧
    Real.log b / 5 ≤ liminf (fun n : ℕ => stiff b n i) atTop ∧
    ∀ᶠ j in atTop, twist b (2*j) i (Real.pi/2) / Z 0 (2*j) (1/2) b ≤ Real.exp (-(2*c₀*b))

end Spec

open Spec

-- Statement-only declarations. The comparator requires matching theorem kinds.
private axiom Goal.microscopic : Microscopic
private axiom Goal.thermal_response : ∀ b : ℝ, 0 < b → Thermal b
private axiom Goal.mass_criterion : isThreshold alpha ∧ (∀ x, isThreshold x → x = alpha) ∧
    IsOpen {b | 0 < b ∧ 0 < μ b} ∧ ∀ b : ℝ, 0 < b → Criterion b
private axiom Goal.plane_power_law : ∀ b : ℝ, 0 < b → PowerBounds b
private axiom Goal.phase_dichotomy : ∀ b : ℝ, 0 < b →
    (Short b ∨ Algebraic b) ∧ ¬(Short b ∧ Algebraic b) ∧
    (Short b ↔ 0 < μ b) ∧ (Algebraic b ↔ μ b = 0)
private axiom Goal.high_temperature : ∀ b : ℝ, 0 < b → b ≤ 897/2500 → Short b
private axiom Goal.cold_ray : ∀ b : ℝ, 2^3502 ≤ b → Algebraic b
private axiom Goal.bkt_endpoints : Edges
private axiom Goal.ordered_response : ∀ b : ℝ, 0 < b → Ordered b
private axiom Goal.stiffness_gap : ∀ b : ℝ, 0 < b → μ b = 0 → Split b
private axiom Goal.quantitative_stiffness : ∀ b : ℝ, 2^3502 ≤ b → Quantitative b
private axiom Goal.massive_response : ∀ b : ℝ, 0 < b →
    (Short b ↔ transverseLimit b = 0) ∧ (Algebraic b ↔ 0 < transverseLimit b) ∧
    (Short b → (∃ C : ℝ, 0 < C ∧ ∀ n q, allowed n q → |F b n q - F b n 0| ≤ C*q^2) ∧
      ∀ (ν : ℕ → ℕ) (f : ℕ → ℝ), Tendsto ν atTop atTop → Tendsto f atTop (𝓝 0) →
        (∀ᶠ j in atTop, allowed (ν j) (f j)) → Tendsto (fun j => F b (ν j) (f j)) atTop (𝓝 0))

theorem microscopic : Microscopic := Goal.microscopic
theorem thermal_response : ∀ b : ℝ, 0 < b → Thermal b := Goal.thermal_response
theorem mass_criterion : isThreshold alpha ∧ (∀ x, isThreshold x → x = alpha) ∧
    IsOpen {b | 0 < b ∧ 0 < μ b} ∧ ∀ b : ℝ, 0 < b → Criterion b := Goal.mass_criterion
theorem plane_power_law : ∀ b : ℝ, 0 < b → PowerBounds b := Goal.plane_power_law
theorem phase_dichotomy : ∀ b : ℝ, 0 < b →
    (Short b ∨ Algebraic b) ∧ ¬(Short b ∧ Algebraic b) ∧
    (Short b ↔ 0 < μ b) ∧ (Algebraic b ↔ μ b = 0) := Goal.phase_dichotomy
theorem high_temperature : ∀ b : ℝ, 0 < b → b ≤ 897/2500 → Short b := Goal.high_temperature
theorem cold_ray : ∀ b : ℝ, 2^3502 ≤ b → Algebraic b := Goal.cold_ray
theorem bkt_endpoints : Edges := Goal.bkt_endpoints
theorem ordered_response : ∀ b : ℝ, 0 < b → Ordered b := Goal.ordered_response
theorem stiffness_gap : ∀ b : ℝ, 0 < b → μ b = 0 → Split b := Goal.stiffness_gap
theorem quantitative_stiffness : ∀ b : ℝ, 2^3502 ≤ b → Quantitative b := Goal.quantitative_stiffness
theorem massive_response : ∀ b : ℝ, 0 < b →
    (Short b ↔ transverseLimit b = 0) ∧ (Algebraic b ↔ 0 < transverseLimit b) ∧
    (Short b → (∃ C : ℝ, 0 < C ∧ ∀ n q, allowed n q → |F b n q - F b n 0| ≤ C*q^2) ∧
      ∀ (ν : ℕ → ℕ) (f : ℕ → ℝ), Tendsto ν atTop atTop → Tendsto f atTop (𝓝 0) →
        (∀ᶠ j in atTop, allowed (ν j) (f j)) → Tendsto (fun j => F b (ν j) (f j)) atTop (𝓝 0)) := Goal.massive_response

end Half
