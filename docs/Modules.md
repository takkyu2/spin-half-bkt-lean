# Module Architecture and Provenance

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This document maps all 574 Lean source files in the repository (`Challenge.lean`,
`Solution.lean`, `Axioms.lean`, `scripts/Interface.lean`, 137 `QXY/` modules,
and 433 `Half/` modules) and records the exact relationship to the companion
Apache-2.0 library [`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25569339)).

## 1. Upstream `QXY/` infrastructure (137 modules)

The 137 modules in [`QXY/`](../QXY/) are adapted from the companion repository
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean) (commit
`df28ba81f88ecdfb5dec920e24060fa5fd73487a`), retaining only the all-spin
finite-volume, double-cover, correlation-decay, mass-criterion, power-law, and
endpoint components needed at spin index $m = 0$ (spin $S = 1/2$, with directed
hopping coefficient $J/2$):

* **134 unchanged modules:** identical to `quantum-bkt-lean` (including the
  clean module-header comments in `QXY/ProductLimit.lean`, `QXY/Far.lean`, and
  `QXY/FourPoint.lean`; `QXY/ProductLimit.lean` descends via `quantum-bkt-lean`
  from the finite-dimensional Lie product limit in `XXZ/Gate.lean` of
  [`square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)).
* **3 trimmed modules:**
  * [`QXY/Model.lean`](../QXY/Model.lean): retains the auxiliary all-spin
    intermediate definitions while moving the core microscopic model and mass
    definitions to the shared header of [`Half/Definitions.lean`](../Half/Definitions.lean)
    and [`Challenge.lean`](../Challenge.lean); Bose–Hubbard definitions are
    omitted.
  * [`QXY/Endpoints.lean`](../QXY/Endpoints.lean): narrows its import from
    large-spin low-temperature modules to [`QXY/Massless.lean`](../QXY/Massless.lean).
  * [`QXY/Transition.lean`](../QXY/Transition.lean): omits the large-spin
    dyadic transition applications (`S ≥ 196`) while keeping the general
    two-endpoint theorem (`two_edges`) used in [`Half/Phases.lean`](../Half/Phases.lean).

No large-spin low-temperature certificate or soft-core Bose–Hubbard module from
`quantum-bkt-lean` is included or imported.

## 2. Spin-1/2 architecture in `Half/` (433 modules)

All 433 modules in [`Half/`](../Half/) are new to this repository (with
[`Half/Tangent.lean`](../Half/Tangent.lean) adapting the real-symmetric
two-time tangent argument of upstream `QXY/HeatPair.lean` to complex Hermitian
matrices).

### 2.1 Microscopic specification, sharpened dichotomy, and full-plane limit

* **Definitions and physical normalization:** [`Half/Definitions.lean`](../Half/Definitions.lean)
  (mirroring the model preamble of [`Challenge.lean`](../Challenge.lean)
  definition-for-definition), [`Half/Model.lean`](../Half/Model.lean) (spin-1/2
  and hard-core boson algebra, mean occupation $1/2$, coupling scaling).
* **Sharpened margins and high-temperature interval:**
  [`Half/Strict.lean`](../Half/Strict.lean) (retaining the negative square in
  the second doubling step to sharpen zero-mass bounds to $d_{2k+4} > 897/5000$
  and $U_N > 91/1000$);
  [`Half/Tangent.lean`](../Half/Tangent.lean),
  [`Half/HopCost.lean`](../Half/HopCost.lean),
  [`Half/Cost.lean`](../Half/Cost.lean),
  [`Half/Kinetic.lean`](../Half/Kinetic.lean) ($U_N \le b/2$ and
  high-temperature exponential phase for $0 < b \le 897/2500$).
* **Inverse-linear lower bound in all directions:**
  [`Half/FarLinear.lean`](../Half/FarLinear.lean) (shell iteration initialized
  by the exterior maximum),
  [`Half/Fold.lean`](../Half/Fold.lean),
  [`Half/FoldTerms.lean`](../Half/FoldTerms.lean),
  [`Half/Graph.lean`](../Half/Graph.lean),
  [`Half/Mirror.lean`](../Half/Mirror.lean),
  [`Half/Flips.lean`](../Half/Flips.lean),
  [`Half/Axis.lean`](../Half/Axis.lean) (parity-independent coordinate
  monotonicity and axial inverse-linear bound),
  [`Half/Dominate.lean`](../Half/Dominate.lean),
  [`Half/Sheets.lean`](../Half/Sheets.lean),
  [`Half/Insert.lean`](../Half/Insert.lean),
  [`Half/Slant.lean`](../Half/Slant.lean),
  [`Half/Lay.lean`](../Half/Lay.lean),
  [`Half/Diagonal.lean`](../Half/Diagonal.lean) (two covers plus fixed-site
  diagonal reflection giving $G_N(a, k) \ge e^{-b\pi^2/2} G_{2N}(a + k, 0)$ and
  `linearFloor b`).
* **All-period plane limit and inverse correlation length:**
  [`Half/Aspect.lean`](../Half/Aspect.lean),
  [`Half/Pauli.lean`](../Half/Pauli.lean),
  [`Half/Lane.lean`](../Half/Lane.lean),
  [`Half/Path.lean`](../Half/Path.lean),
  [`Half/Test.lean`](../Half/Test.lean),
  [`Half/Strip.lean`](../Half/Strip.lean),
  [`Half/Fourth.lean`](../Half/Fourth.lean),
  [`Half/Lebowitz.lean`](../Half/Lebowitz.lean) (equal-time four-point bound
  from conserved charge and three crossed inequalities),
  [`Half/Variance.lean`](../Half/Variance.lean),
  [`Half/Spacing.lean`](../Half/Spacing.lean),
  [`Half/Sample.lean`](../Half/Sample.lean),
  [`Half/Geometric.lean`](../Half/Geometric.lean),
  [`Half/Plane.lean`](../Half/Plane.lean) (all-period plane limit $G$ on $\mathbb{Z}^2$),
  [`Half/Obstruction.lean`](../Half/Obstruction.lean),
  [`Half/Bounds.lean`](../Half/Bounds.lean),
  [`Half/CorrelationLength.lean`](../Half/CorrelationLength.lean) (equality of
  axial inverse correlation length and twist mass),
  [`Half/Perimeter.lean`](../Half/Perimeter.lean) (full-plane strict positivity
  and $\ell^1$ power-law upper bound).

### 2.2 Finite-time representation, static stiffnesses, and separation

* **Dimer time discretization and Peierls curvatures:**
  [`Half/Dimer.lean`](../Half/Dimer.lean),
  [`Half/Web.lean`](../Half/Web.lean),
  [`Half/Flux.lean`](../Half/Flux.lean),
  [`Half/Ribbon.lean`](../Half/Ribbon.lean),
  [`Half/Probe.lean`](../Half/Probe.lean),
  [`Half/Expectation.lean`](../Half/Expectation.lean),
  [`Half/Second.lean`](../Half/Second.lean),
  [`Half/RealTilt.lean`](../Half/RealTilt.lean),
  [`Half/Cylinder.lean`](../Half/Cylinder.lean) (cylinder normalization
  $1 \le Z_{L, P} / r_P^L \le \exp(c (\pi/2)^2 P / L)$ for arbitrary parity).
* **Finite-volume minimum-mode gap at $\mu(b) = 0$:**
  [`Half/ColumnField.lean`](../Half/ColumnField.lean),
  [`Half/Batch.lean`](../Half/Batch.lean),
  [`Half/TwoBands.lean`](../Half/TwoBands.lean),
  [`Half/Sandwich.lean`](../Half/Sandwich.lean),
  [`Half/Segment.lean`](../Half/Segment.lean),
  [`Half/Stationary.lean`](../Half/Stationary.lean),
  [`Half/Mode.lean`](../Half/Mode.lean),
  [`Half/PairedMode.lean`](../Half/PairedMode.lean),
  [`Half/Antipodes.lean`](../Half/Antipodes.lean),
  [`Half/Normalize.lean`](../Half/Normalize.lean),
  [`Half/BandFourth.lean`](../Half/BandFourth.lean),
  [`Half/Quantized.lean`](../Half/Quantized.lean),
  [`Half/Relay.lean`](../Half/Relay.lean),
  [`Half/GapScale.lean`](../Half/GapScale.lean),
  [`Half/Separation.lean`](../Half/Separation.lean).
* **Replica clustering and local current-covariance limit:**
  [`Half/SignCost.lean`](../Half/SignCost.lean) through
  [`Half/Island.lean`](../Half/Island.lean) (two-replica bond-phase difference
  clustering via a logarithmic plateau potential);
  [`Half/Embed.lean`](../Half/Embed.lean),
  [`Half/Mesa.lean`](../Half/Mesa.lean),
  [`Half/PhaseTile.lean`](../Half/PhaseTile.lean) through
  [`Half/SpotLimit.lean`](../Half/SpotLimit.lean),
  [`Half/Approx.lean`](../Half/Approx.lean),
  [`Half/Local.lean`](../Half/Local.lean).
* **Longitudinal summation and oscillatory transverse tail:**
  [`Half/Pin.lean`](../Half/Pin.lean) through
  [`Half/Bands.lean`](../Half/Bands.lean) (separated-band bound);
  [`Half/CutTrace.lean`](../Half/CutTrace.lean) through
  [`Half/Marginal.lean`](../Half/Marginal.lean) ($-3/2$ longitudinal envelope
  and column-sum convergence);
  [`Half/Periodic.lean`](../Half/Periodic.lean) through
  [`Half/Rational.lean`](../Half/Rational.lean),
  [`Half/EndCost.lean`](../Half/EndCost.lean),
  [`Half/OddCost.lean`](../Half/OddCost.lean),
  [`Half/FourierTail.lean`](../Half/FourierTail.lean),
  [`Half/Range.lean`](../Half/Range.lean),
  [`Half/Thermodynamic.lean`](../Half/Thermodynamic.lean),
  [`Half/LongWave.lean`](../Half/LongWave.lean),
  [`Half/Static.lean`](../Half/Static.lean).
* **Massive-phase quadratic momentum bound and joint limit:**
  [`Half/RadiusSum.lean`](../Half/RadiusSum.lean),
  [`Half/CrossKubo.lean`](../Half/CrossKubo.lean),
  [`Half/SmallMomentum.lean`](../Half/SmallMomentum.lean),
  [`Half/Kubo.lean`](../Half/Kubo.lean),
  [`Half/RealDirection.lean`](../Half/RealDirection.lean),
  [`Half/CrossTerm.lean`](../Half/CrossTerm.lean),
  [`Half/CurrentEnvelope.lean`](../Half/CurrentEnvelope.lean),
  [`Half/HighResponse.lean`](../Half/HighResponse.lean).

### 2.3 Low-temperature spin-1/2 quarter-turn free energy and quantitative stiffness

* **Real Pauli Gaussian bound, state filtering, and weak measurements:**
  [`Half/Gram.lean`](../Half/Gram.lean) through
  [`Half/Gaussian.lean`](../Half/Gaussian.lean) (algebraic reflection-positivity
  Gaussian bound for bond differences);
  [`Half/Trial.lean`](../Half/Trial.lean) through
  [`Half/SoftTail.lean`](../Half/SoftTail.lean) (trace tangent inequality and
  exponential tails);
  [`Half/Tap.lean`](../Half/Tap.lean) through
  [`Half/Weak.lean`](../Half/Weak.lean) (two-outcome weak measurement bounds).
* **Infrared patch bound, dyadic scale ascent, and block readout laws:**
  [`Half/Central.lean`](../Half/Central.lean) through
  [`Half/ModeTest.lean`](../Half/ModeTest.lean) (finite Fourier kernel bounds);
  [`Half/Put.lean`](../Half/Put.lean) through
  [`Half/BoxLow.lean`](../Half/BoxLow.lean) (local low-frequency weight on
  disjoint patches);
  [`Half/Digits.lean`](../Half/Digits.lean),
  [`Half/Calibration.lean`](../Half/Calibration.lean),
  [`Half/Ascend.lean`](../Half/Ascend.lean),
  [`Half/Amplitude.lean`](../Half/Amplitude.lean);
  [`Half/Readout.lean`](../Half/Readout.lean) through
  [`Half/Small.lean`](../Half/Small.lean) (simultaneous small-amplitude
  suppression);
  [`Half/Layout.lean`](../Half/Layout.lean) through
  [`Half/DropLarge.lean`](../Half/DropLarge.lean) (inter-block gradient
  exponential moments).
* **Quarter-turn transfer strips and odd-observable improvement:**
  [`Half/Doublet.lean`](../Half/Doublet.lean),
  [`Half/SpinSeam.lean`](../Half/SpinSeam.lean),
  [`Half/RealTick.lean`](../Half/RealTick.lean),
  [`Half/RealMatch.lean`](../Half/RealMatch.lean) through
  [`Half/Signal.lean`](../Half/Signal.lean);
  [`Half/Chain.lean`](../Half/Chain.lean) through
  [`Half/Receipt.lean`](../Half/Receipt.lean);
  [`Half/Form.lean`](../Half/Form.lean),
  [`Half/Taylor.lean`](../Half/Taylor.lean),
  [`Half/OddQuadratic.lean`](../Half/OddQuadratic.lean),
  [`Half/NoFee.lean`](../Half/NoFee.lean),
  [`Half/Improve.lean`](../Half/Improve.lean) (odd constant-error removal);
  [`Half/Ray.lean`](../Half/Ray.lean) through
  [`Half/Sleeve.lean`](../Half/Sleeve.lean) (finite-width Schatten comparison);
  [`Half/Panel.lean`](../Half/Panel.lean) through
  [`Half/BandOp.lean`](../Half/BandOp.lean);
  [`Half/Mass.lean`](../Half/Mass.lean) through
  [`Half/Measured.lean`](../Half/Measured.lean) (height induction, moving-window
  local squared-sum control, and untwisted torus readout laws).
* **Period-4 measured angles and multiscale integer charge repair:**
  [`Half/Turns.lean`](../Half/Turns.lean),
  [`Half/Azimuth.lean`](../Half/Azimuth.lean),
  [`Half/Ports.lean`](../Half/Ports.lean),
  [`Half/Directions.lean`](../Half/Directions.lean),
  [`Half/Angular.lean`](../Half/Angular.lean) (angle jumps with equivariant
  half-turn tie bits and strip pressure bound);
  [`Half/Near.lean`](../Half/Near.lean) through
  [`Half/Scope.lean`](../Half/Scope.lean) (local opposite-charge matching and
  integer curl identity in [`Half/Residue.lean`](../Half/Residue.lean));
  [`Half/QuotientGrid.lean`](../Half/QuotientGrid.lean) through
  [`Half/ViewValues.lean`](../Half/ViewValues.lean) (periodic torus readout);
  [`Half/Spread.lean`](../Half/Spread.lean) through
  [`Half/FullField.lean`](../Half/FullField.lean) (corrected-field quadratic
  pressure from earlier scales);
  [`Half/InitialCharge.lean`](../Half/InitialCharge.lean) through
  [`Half/VortexBound.lean`](../Half/VortexBound.lean) (strong induction via
  failed-pair bit flips, crowded neighborhoods, and clean-annulus summation by
  parts).
* **Twisted rectangles, width rounding, half-angle mixtures, and final assembly:**
  [`Half/Alarm.lean`](../Half/Alarm.lean) through
  [`Half/Terminal.lean`](../Half/Terminal.lean) (terminal charge suppression);
  [`Half/CycleTurn.lean`](../Half/CycleTurn.lean) through
  [`Half/Aligned.lean`](../Half/Aligned.lean) (aligned quarter-turn ratio);
  [`Half/PowerChange.lean`](../Half/PowerChange.lean) through
  [`Half/RatioChange.lean`](../Half/RatioChange.lean),
  [`Half/ThresholdIndex.lean`](../Half/ThresholdIndex.lean) through
  [`Half/EveryWidth.lean`](../Half/EveryWidth.lean) (arbitrary large even
  widths and aspect-bounded heights);
  [`Half/Bilinear.lean`](../Half/Bilinear.lean) through
  [`Half/ArcCoins.lean`](../Half/ArcCoins.lean),
  [`Half/ArcScale.lean`](../Half/ArcScale.lean),
  [`Half/ArcCurvature.lean`](../Half/ArcCurvature.lean),
  [`Half/ArcRay.lean`](../Half/ArcRay.lean),
  [`Half/ColdRay.lean`](../Half/ColdRay.lean),
  [`Half/Phases.lean`](../Half/Phases.lean),
  [`Half/Thesis.lean`](../Half/Thesis.lean).

## 3. Standalone specification, axiom checks, and verification scripts

* [`Challenge.lean`](../Challenge.lean): self-contained specification (282
  lines, 7 `Mathlib` imports) declaring the twelve private goals and public
  target theorems; never imported by any proof module.
* [`Solution.lean`](../Solution.lean): proves all twelve comparison targets
  from [`Half/Thesis.lean`](../Half/Thesis.lean) and
  [`Half/HighResponse.lean`](../Half/HighResponse.lean).
* [`Axioms.lean`](../Axioms.lean): runs `#print axioms` on all twelve targets.
* [`scripts/Interface.lean`](../scripts/Interface.lean),
  [`scripts/check.py`](../scripts/check.py),
  [`scripts/verify.sh`](../scripts/verify.sh),
  [`scripts/compare.sh`](../scripts/compare.sh): adapted from
  `quantum-bkt-lean` to audit all local declarations, model equality, axiom
  usage, and dual-kernel `lake comparator` replay.
* [`scripts/record.py`](../scripts/record.py) and
  [`scripts/series.py`](../scripts/series.py): resource-sampling recorder and
  independent exact rational Taylor-series convention check.
