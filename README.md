# Berezinskii–Kosterlitz–Thouless Transition and Distinct Static Superfluid Stiffnesses in the Two-Dimensional Spin-1/2 Quantum XY Model

Consider the zero-field nearest-neighbor spin-1/2 quantum XY ferromagnet
(equivalently, hard-core lattice bosons at half filling) on periodic
two-dimensional square tori $\Lambda_N = (\mathbb{Z} / N\mathbb{Z})^2$ of
arbitrary integer side length $N = n + 4 \ge 4$ ($n \in \mathbb{N}$). At each
site $x \in \Lambda_N$, set $S_x^+ = \lvert 1 \rangle\langle 0 \rvert$,
$S_x^- = (S_x^+)^\dagger$, $S_x^x = (S_x^+ + S_x^-) / 2$, and
$S_x^y = (S_x^+ - S_x^-) / (2\mathrm{i})$. Acting on the full
$2^{N^2}$-dimensional Hilbert space (summing over all on-site occupation numbers
without projecting onto a fixed particle-number or magnetization sector), the
Hamiltonian with coupling $J > 0$ and inverse temperature $\beta > 0$
(dimensionless inverse temperature $b = \beta J > 0$) is

$$
H
  = -J \sum_{\langle x, y \rangle} \bigl(S_x^x S_y^x + S_x^y S_y^y\bigr)
  = -\frac{J}{2} \sum_{\langle x, y \rangle} \bigl(S_x^+ S_y^- + S_x^- S_y^+\bigr),
$$

where each undirected nearest-neighbor bond $\langle x, y \rangle$ appears once
in the sum. In the full Gibbs trace $Z_N(0) = \mathrm{Tr}(e^{-\beta H})$, the
mean on-site occupation $\langle S_x^+ S_x^- \rangle_{\beta, N}$ equals $1/2$
identically at every site and every $J, \beta > 0$.

Define the equal-time two-point function $G_N(x)$, the quarter-twist partition
deficit $d_N$, and the dimensionless helicity modulus $U_N$ for a total phase
twist $\theta \in \mathbb{R}$ placed across a single periodic seam normal to
coordinate axis $i \in \lbrace \text{horizontal}, \text{vertical} \rbrace$:

$$
G_N(x) = \frac{\mathrm{Tr}\bigl(e^{-\beta H} S_0^+ S_x^-\bigr)}{Z_N(0)},
\qquad
d_N = 1 - \frac{Z_N(\pi / 2)}{Z_N(0)},
\qquad
U_N = \beta \Upsilon_N = -\left.\frac{\partial^2}{\partial \theta^2} \log Z_N(\theta)\right\vert_{\theta = 0}.
$$

More generally, for any real field $f$ on positively oriented bonds, define the
Peierls-twisted partition function $Z_N(t f)$ by weighting forward and reverse
oriented hops on bond $e$ by $e^{\pm \mathrm{i} t f_e}$, and set
$K_N(f) = -\partial_t^2 \log Z_N(t f)\vert_{t = 0}$. Placing the vertical-bond
fields $f_c(x) = \cos(q x) / N$ and $f_s(x) = \sin(q x) / N$ on vertical bonds
in column $x$ (and zero on horizontal bonds), define the static transverse
response

$$
F_N(q) = K_N(f_c) + K_N(f_s),
\qquad
F_N(0) = U_N,
\qquad
0 < d_N \le U_N \le \frac{b}{2},
\qquad
0 \le F_N(q) \le \frac{b}{2}.
$$

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization adapts the
finite-volume and all-spin dichotomy infrastructure of
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean) (which
established positive-temperature BKT transitions for large spins $S \ge 196$
and soft-core Bose–Hubbard well centers $\nu \ge 2^{15456}$) and proves from
first principles at the extreme quantum limit $S = 1/2$ four main results at
fixed microscopic interactions, without assuming monotonicity in temperature:

**1. Full-plane correlation limit, inverse correlation length, and sharp phase dichotomy.**
Let $D$ and $R$ denote the $\ell^1$ (taxicab / graph) and $\ell^\infty$
distances (using shortest periodic representatives on $\Lambda_N$), and let
$\alpha \in (7/40, 9/50)$ be the unique root in that interval of
$[2(1 - \alpha)^2 - 1]^2 = \alpha(1 - \alpha)^2$. At every fixed $b > 0$, the
full-plane limit $G(z) = \lim_{N \to \infty} G_N(z \bmod N)$ exists across
**all integer periods** $N \ge 4$ (odd and even alike), satisfies the
all-temperature power-law upper bound
$0 < G_N(x) \le (1 + D(x))^{-\eta_b}$ and $0 < G(z) \le (1 + D(z))^{-\eta_b}$
with $\eta_b = [128(1 + b/2)]^{-1}$ and vanishing condensate density
$N^{-2} \sum_x G_N(x) \to 0$, and has axial inverse correlation length equal to
the even-period twist mass:

$$
\mu(b)
  = \sup_{N \ge 4,\thinspace N\text{ even}} \frac{1}{N} \log\frac{\alpha}{d_N}
  = \lim_{k \to \infty} \frac{-\log G(k, 0)}{k}
  = \lim_{N \to \infty,\thinspace N\text{ even}} \frac{-\log d_N}{N}
  = \lim_{N \to \infty,\thinspace N\text{ even}} \frac{-\log U_N}{N}
  \ge 0.
$$

Every fixed $b > 0$ belongs to exactly one of two phases, with consequences
valid across all integer periods $N \ge 4$ and on the full plane $\mathbb{Z}^2$:

| Phase | Equivalent criterion | Correlations and dimensionless stiffness |
| --- | --- | --- |
| Exponential (`Short b`, $\mu(b) > 0$) | $d_N < \alpha$ for some even $N \ge 4$ | For every $0 < r < \mu(b)$, $G(z) \le C_{b, r} e^{-r R(z)}$, $G_N(x) \le C_{b, r} e^{-r R(x)}$, and $U_N \le C_{b, r} N^2 e^{-r N} \to 0$ |
| Algebraic (`Algebraic b`, $\mu(b) = 0$) | $d_N \ge \alpha$ for all even $N \ge 4$ | $G_N(x) \ge c_b / (1 + D(x))$ and $G(z) \ge c_b / (1 + D(z))$ for a common $c_b > 0$; $U_N > 91/1000 > 2/25$ for every $N \ge 4$; $U_N \ge d_N > 897/5000 > \alpha$ for every even $N \ge 4$ |

**2. Fixed-temperature spin-1/2 BKT transition and finite transition endpoints.**
The positive-mass set $\lbrace b > 0 : \mu(b) > 0 \rbrace$ is open, contains
the high-temperature interval $0 < b \le 897/2500$, and is disjoint from the
unbounded low-temperature ray $b \ge 2^{3502}$, where $\mu(b) = 0$ holds at
fixed temperature. Consequently, there exist finite positive transition
endpoints

$$
\frac{897}{2500} < u \le v \le 2^{3502}
$$

such that $(0, u)$ lies entirely in the exponential phase, $u$ and $[v, \infty)$
lie in the algebraic phase, and every $s < v$ admits a positive-mass point
$b \in (s, v)$ with $b > 0$.

**3. Ordered long-wavelength transverse response and strict separation of the two static stiffnesses.**
At every fixed $b > 0$ and every interior momentum $q \in (0, \pi)$, for any
sequence of periods $N_j \to \infty$ and allowed lattice momenta $q_j \to q$
(meaning $N_j q_j \in 2\pi \mathbb{Z}$ eventually), $F_{N_j}(q_j)$ converges to
a common monotone limit $F_\infty(q)$, whose right limit
$T(b) = \lim_{q \downarrow 0} F_\infty(q) = \beta \Upsilon_{\mathrm{tr}} \in [0, b/2]$
exists. Throughout the **entire zero-mass phase** $\mu(b) = 0$, the ordered
transverse stiffness strictly exceeds the even-period upper limit of the
uniform twist curvature, with a strictly positive finite-volume gap already at
the smallest nonzero lattice momentum $2\pi / N$:

$$
0 < \liminf_{N\text{ even}} U_N
  \le \limsup_{N\text{ even}} U_N
  < T(b),
\qquad
\liminf_{N\text{ even}} \bigl[F_N(2\pi / N) - U_N\bigr] > 0.
$$

Conversely, throughout the **entire massive phase** $\mu(b) > 0$, there exists
$C_b > 0$ such that $\lvert F_N(q) - U_N \rvert \le C_b q^2$ uniformly for
every period $N \ge 4$ and every allowed momentum $q$; thus $F_{N_j}(q_j) \to 0$
along every joint limit with $N_j \to \infty$ and $q_j \to 0$. In particular,
$T(b) = 0 \iff \mu(b) > 0$ and $T(b) > 0 \iff \mu(b) = 0$.

**4. Quantitative low-temperature stiffness bounds.**
For every fixed $b \ge 2^{3502}$, setting $c_0 = 1 / (8 \times 10^{175}) \ge 2^{-620}$,

$$
\liminf_{N\text{ even}} \frac{\Upsilon_N}{J} \ge c_0,
\qquad
\frac{\Upsilon_{\mathrm{tr}}}{J} > c_0,
\qquad
\liminf_{N \to \infty} U_N \ge \frac{\log b}{5} > 0,
$$

where the third bound holds along **all integer periods** (odd and even alike),
and $Z_N(\pi / 2) / Z_N(0) \le e^{-2 c_0 b}$ for all sufficiently large even
periods $N$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies twelve comparison targets in the
`Half` namespace checked by Lake Comparator. [Challenge.lean](Challenge.lean)
(282 physical lines, 14,212 bytes) imports only 7 pinned `Mathlib` submodules
(within Palomar's preferred 300-line / 32 KiB review surface) and states the
twelve goals via twelve `private axiom Goal.*` declarations passed to matching
public theorems. [Solution.lean](Solution.lean) proves all twelve targets from
[`Half/`](Half/) and [`QXY/`](QXY/) without importing `Challenge.lean`,
contains zero `sorry` placeholders, and depends solely on Lean's three standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`microscopic`](Challenge.lean#L262) | Proves `spin 0 = 1/2`, state-space cardinality $2^{(n+4)^2}$, bond count $2(n+4)^2$ and simple-graph properties, hard-core algebra ($(S_x^+)^2 = 0$, $S_x^+ S_x^- = n_x$, $S_x^- S_x^+ + n_x = 1$, off-site commutation), exact agreement `H 0 n (J/2) = xy n J`, mean occupation $1/2$ at every site, and scaling to dimensionless $b = \beta J$ for all $J, \beta > 0$. | [Solution](Solution.lean#L16) |
| [`thermal_response`](Challenge.lean#L263) | For every $b > 0$ and every period $N = n + 4 \ge 4$, proves $Z_N(0) > 0$, Hermiticity of `twistedH` and `peierls`, positivity and vanishing imaginary part of `twist` and `probeZ`, genuine first and second derivatives at $0$ (`HasDerivAt`), $0 < d_N < 1$, $d_N \le U_N \le b/2$, $F_N(0) = U_N$, and $0 \le F_N(q) \le b/2$ for all real $q$. | [Solution](Solution.lean#L19) |
| [`mass_criterion`](Challenge.lean#L264) | Proves existence and uniqueness of the threshold $\alpha \in (7/40, 9/50)$, openness of $\lbrace b > 0 : \mu(b) > 0 \rbrace$, and for every $b > 0$: $\mu(b) \ge 0$, $G(k, 0) > 0$, exact equality of the plane axial inverse correlation length with $\mu(b)$, boundedness of `boxRate`, equivalence of $r < \mu(b)$ with finite-box deficit decay and of $\mu(b) = 0$ with $\forall k,\thinspace d_{2k+4} \ge \alpha$, and exact even-period logarithmic rates for $d_N$ and $U_N$. | [Solution](Solution.lean#L22) |
| [`plane_power_law`](Challenge.lean#L266) | For every $b > 0$, proves $\eta_b = [128(1 + b/2)]^{-1} > 0$, convergence $G_N(z \bmod N) \to G(z)$ across all integer periods $N \ge 4$ for every $z \in \mathbb{Z}^2$, strict positivity and power-law upper bounds $0 < G_N(x) \le (1 + D(x))^{-\eta_b}$ and $0 < G(z) \le (1 + D(z))^{-\eta_b}$, and vanishing condensate density $N^{-2} \sum_x G_N(x) \to 0$. | [Solution](Solution.lean#L27) |
| [`phase_dichotomy`](Challenge.lean#L267) | For every $b > 0$, proves that `Short b` and `Algebraic b` are mutually exclusive and exhaustive, with `Short b ↔ 0 < μ b` and `Algebraic b ↔ μ b = 0`. | [Solution](Solution.lean#L30) |
| [`high_temperature`](Challenge.lean#L270) | Proves `Short b` for every $0 < b \le 897/2500$. | [Solution](Solution.lean#L36) |
| [`cold_ray`](Challenge.lean#L271) | Proves `Algebraic b` for every $b \ge 2^{3502}$ (fixed-temperature spin-1/2 BKT phase). | [Solution](Solution.lean#L39) |
| [`bkt_endpoints`](Challenge.lean#L272) | Proves the existence of finite transition endpoints $897/2500 < u \le v \le 2^{3502}$ with `Short b` on $(0, u)$, `Algebraic u`, `Algebraic b` on $[v, \infty)$, and positive-mass witnesses in $(s, v) \cap (0, \infty)$ for every $s < v$. | [Solution](Solution.lean#L42) |
| [`ordered_response`](Challenge.lean#L273) | For every $b > 0$, proves existence of approximating allowed momenta and sequence-independent convergence $F_{N_j}(q_j) \to F_\infty(q)$ for every $q \in (0, \pi)$, monotonicity of $F_\infty$ on $(0, \pi)$, and existence of $T(b) = \lim_{q \downarrow 0} F_\infty(q) \in [0, b/2]$. | [Solution](Solution.lean#L45) |
| [`stiffness_gap`](Challenge.lean#L274) | Throughout the entire zero-mass phase ($b > 0$, $\mu(b) = 0$), proves `Ordered b`, $0 < \liminf_{j \to \infty} U_{2j+4} \le \limsup_{j \to \infty} U_{2j+4} < T(b)$, and $\liminf_{j \to \infty} [F_{2j+4}(2\pi/(2j+4)) - U_{2j+4}] > 0$ for both coordinate axes. | [Solution](Solution.lean#L48) |
| [`quantitative_stiffness`](Challenge.lean#L275) | For every $b \ge 2^{3502}$ with $c_0 = 1 / (8 \times 10^{175}) \ge 2^{-620}$, proves $T(b)/b > c_0$, $\liminf_{j \to \infty} U_{2j+4}/b \ge c_0$, all-period $\liminf_{n \to \infty} U_{n+4} \ge (\log b)/5 > 0$, and eventually $Z_{2j+4}(\pi/2)/Z_{2j+4}(0) \le e^{-2 c_0 b}$ for both axes. | [Solution](Solution.lean#L51) |
| [`massive_response`](Challenge.lean#L276) | For every $b > 0$, proves `Short b ↔ transverseLimit b = 0`, `Algebraic b ↔ 0 < transverseLimit b`, and under `Short b` both the uniform bound $\lvert F_N(q) - F_N(0) \rvert \le C q^2$ for all $N$ and allowed $q$ and vanishing of $F_{N_j}(q_j) \to 0$ along arbitrary joint limits $N_j \to \infty$, $q_j \to 0$ with allowed momenta. | [Solution](Solution.lean#L54) |

## Reading the specification

All twelve theorems are formulated directly in terms of finite-dimensional
matrix exponentials and traces on the square torus $\Lambda_N = (\mathbb{Z}/N\mathbb{Z})^2$
($N = n + 4 \ge 4$), with no external statistical-mechanics axioms.

| Component | Meaning |
| --- | --- |
| [Lattice, spin-1/2 operators, and Hamiltonian](Challenge.lean#L26) | `side n = n + 4`, `Site n = ZMod (side n) × ZMod (side n)`, `State 0 n = Site n → Fin 2`, `raise`, `lower`, `hop`, `H 0 n (J/2)`, and `xy n J` define the spin-1/2 XY ferromagnet and hard-core boson occupation `occ x`. |
| [Seam twist, mass, and full-plane correlation](Challenge.lean#L66) | `twistedH`, `twistedZ`, `D`, `U`, `alpha`, `boxRate`, `mass`, and `Half.green`, `Half.twist`, `Half.drop`, `Half.stiff`, `Half.μ`, and `Half.plane` encode the equal-time correlation, quarter-twist deficit, uniform helicity modulus, twist mass, and plane limit. |
| [Peierls response and ordered transverse limit](Challenge.lean#L143) | `Spec.peierls`, `Spec.probeZ`, `Spec.curvature`, `Spec.verticalField`, `Spec.F`, `Spec.allowed`, `Spec.first`, `Spec.planeF`, and `Spec.transverseLimit` define the general Peierls curvature, the static transverse response $F_N(q)$, momentum quantization, and the ordered limit $T(b) = \lim_{q \downarrow 0} \lim_{N \to \infty} F_N(q_N)$. |
| [Phase and stiffness predicates](Challenge.lean#L166) | `PowerBounds`, `Short`, `Algebraic`, `Criterion`, `Edges`, `Thermal`, `Ordered`, `Split`, `c₀`, and `Quantitative` bundle the twelve public theorem conclusions. |

An independent exact rational Taylor-series check on $4 \times 4$ and
$5 \times 5$ tori through degree $5$ in [`scripts/series.py`](scripts/series.py)
enumerates all closed directed hop words with no randomization or
Trotterization, verifying the Hamiltonian normalization, seam twist conventions,
$F_N(0) = U_N$, leading winding coefficients $[b^4] U_4 = [b^4] d_4 = 1/32$ and
$[b^5] U_5 = [b^5] d_5 = 5/512$, and (for allowed lattice momenta
$N q \in 2\pi\mathbb{Z}$) the fourth-order transverse excess
$[b^4]\thinspace (F_N(q) - U_N) = (1 - \cos q)/64$ for both $N = 4$ and $N = 5$.

## How the proof works

The formal proof combines the adapted all-spin finite-volume engine in
[`QXY/`](QXY/) with 433 new spin-1/2 modules in [`Half/`](Half/) organized into
six stages:

1. **Microscopic equivalence and sharpened finite-volume dichotomy.**
   [`Half/Model.lean`](Half/Model.lean) establishes the spin-1/2 / hard-core
   boson algebra, mean occupation $1/2$, and coupling normalization.
   [`Half/Strict.lean`](Half/Strict.lean) retains the negative quadratic term in
   the second doubling step to sharpen the zero-mass lower bounds to
   $d_{2k+4} > 897/5000$ and $U_N > 91/1000$, while
   [`Half/Kinetic.lean`](Half/Kinetic.lean) proves the diamagnetic upper bound
   $U_N \le b/2$, placing $0 < b \le 897/2500$ in the exponential phase.
2. **Full-plane correlation limit, inverse-linear lower bound, and mass identity.**
   Two double covers separated by a fixed-site diagonal reflection
   ([`Half/Diagonal.lean`](Half/Diagonal.lean)) transfer the axial shell lower
   bound to all directions with a fixed temperature-dependent factor
   $e^{-b\pi^2/2}$, giving $G_N(x) \ge c_b / (1 + D(x))$. Averaging $k$
   separated translates of a local spin pair on reference squares of side
   $4 k^2$ with a Lebowitz-type four-point bound ([`Half/Lebowitz.lean`](Half/Lebowitz.lean),
   [`Half/Variance.lean`](Half/Variance.lean)) and dyadic Schwarz comparisons
   yields the all-period plane limit $G(z)$ ([`Half/Plane.lean`](Half/Plane.lean)).
   Iterating the shell obstruction along $N = 2j(k+1) + 4$ identifies the plane
   axial inverse correlation length with the twist mass $\mu(b)$
   ([`Half/CorrelationLength.lean`](Half/CorrelationLength.lean)), and
   [`Half/Perimeter.lean`](Half/Perimeter.lean) establishes strict positivity
   and the graph-distance power upper bound on $\mathbb{Z}^2$.
3. **Single-slice block measurements and simultaneous small-amplitude suppression.**
   In the real Pauli basis ($\rho = b/4$), reflection positivity yields a
   Gaussian bound on bond differences ([`Half/Gaussian.lean`](Half/Gaussian.lean)).
   For $\rho \ge 2^{3500}$ and dyadic block scale $a$ with
   $10^8 a \le \rho < 2 \cdot 10^8 a$, a trace tangent inequality, two-outcome
   weak measurements, a local infrared lower bound on small patches
   ([`Half/BoxLow.lean`](Half/BoxLow.lean)), and dyadic scale ascent
   ([`Half/Amplitude.lean`](Half/Amplitude.lean)) prove exponential suppression
   of simultaneous small block magnetizations
   $\Pr(\forall u \in A,\thinspace \lVert M_u \rVert^2 \le 10^{-5}) \le \exp(-\rho \lvert A \rvert / 10^{25})$
   ([`Half/Small.lean`](Half/Small.lean)) alongside an exponential gradient
   bound ([`Half/Measured.lean`](Half/Measured.lean)).
4. **Odd strip propagation, multiscale integer-charge repair, and quarter-turn free energy.**
   An exact real-variable improvement lemma ([`Half/Improve.lean`](Half/Improve.lean))
   turns a small constant error $y^3 + D t^2$ for reflection-odd strip
   observables into $(D + 10^5 y) t^2$, enabling summable height induction.
   Period-4 measured angles with equivariant tie-breaking bits have integer
   curls $\mathrm{curl}\, A = 4 Q$ ($\lvert Q \rvert \le 2$) and obey an
   exponential-moment strip bound ([`Half/Angular.lean`](Half/Angular.lean)).
   Local scale-by-scale cancellation of opposite residual charges along
   two-segment lattice paths ([`Half/Residue.lean`](Half/Residue.lean)) closes a
   strong induction on sparse residual-charge families
   ([`Half/VortexBound.lean`](Half/VortexBound.lean)) using a lagged corrected
   field (`lag n = n / 8192`, [`Half/FullField.lean`](Half/FullField.lean)) and
   clean-annulus discrete summation by parts. Transferring to twisted
   rectangles, separating charged and charge-free events
   ([`Half/Terminal.lean`](Half/Terminal.lean), [`Half/Aligned.lean`](Half/Aligned.lean)),
   and removing width alignment via transfer-matrix power comparison
   ([`Half/RatioChange.lean`](Half/RatioChange.lean)) establishes
   $W_{L,M} = \log[Z_{L,M}(0)/Z_{L,M}(\pi/2)] \ge \rho / 10^{175}$ on all
   sufficiently large aspect-bounded even-width rectangles
   ([`Half/EveryWidth.lean`](Half/EveryWidth.lean)).
5. **Half-angle cosine mixtures, quantitative stiffness, and transition endpoints.**
   In a folded two-leg basis preserving a nonnegative cone in $\cos(t/2)$
   ([`Half/ArcCoins.lean`](Half/ArcCoins.lean)), comparing curvatures gives
   $U_N \ge W_{N,N} / 2$ and, via a double cover in one direction,
   $U_N \ge e^{-4 U_N} W_{2N, N}$ for all parities
   ([`Half/ArcCurvature.lean`](Half/ArcCurvature.lean)). For $b \ge 2^{3502}$
   this forces $\mu(b) = 0$, $\liminf_{N \text{ even}} U_N / b \ge c_0$, and
   all-period $\liminf_{N \to \infty} U_N \ge (\log b)/5$
   ([`Half/ArcRay.lean`](Half/ArcRay.lean), [`Half/ColdRay.lean`](Half/ColdRay.lean)),
   while openness of $\lbrace b > 0 : \mu(b) > 0 \rbrace$ yields the transition
   endpoints $897/2500 < u \le v \le 2^{3502}$ ([`Half/Phases.lean`](Half/Phases.lean)).
6. **Ordered transverse response, strict stiffness separation, and massive collapse.**
   A finite-time dimer representation ([`Half/Ribbon.lean`](Half/Ribbon.lean),
   [`Half/Second.lean`](Half/Second.lean)) expresses $F_N(q)$ via signed bond
   currents. On even tori with $\mu(b) = 0$, a staircase phase profile, three-band
   winding quantization, and iterated Schwarz propagation prove a uniform
   finite-volume gap $F_N(2\pi/N) \ge U_N + \epsilon_b$
   ([`Half/GapScale.lean`](Half/GapScale.lean), [`Half/Separation.lean`](Half/Separation.lean)).
   Replica phase-difference clustering ([`Half/Island.lean`](Half/Island.lean)),
   a $-3/2$ longitudinal envelope ([`Half/Marginal.lean`](Half/Marginal.lean)),
   and an exact oscillatory transfer-matrix identity with denominator
   $\lambda^2 + \sigma^2 - 2\lambda\sigma\cos q$
   ([`Half/Rational.lean`](Half/Rational.lean), [`Half/Range.lean`](Half/Range.lean))
   establish the sequence-independent monotone limit $F_\infty(q)$ on $(0, \pi)$
   ([`Half/Thermodynamic.lean`](Half/Thermodynamic.lean)) and the strict
   separation $\limsup_{N \text{ even}} U_N < T(b)$
   ([`Half/LongWave.lean`](Half/LongWave.lean)). Conversely, for $\mu(b) > 0$,
   rotating the complex Peierls tilt to a real Duhamel tilt and applying
   two-current exponential decay ([`Half/CrossKubo.lean`](Half/CrossKubo.lean),
   [`Half/CurrentEnvelope.lean`](Half/CurrentEnvelope.lean)) yields
   $\lvert F_N(q) - U_N \rvert \le C_b q^2$ and vanishing joint limits
   ([`Half/HighResponse.lean`](Half/HighResponse.lean)).

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical overview
and [docs/Modules.md](docs/Modules.md) for the complete module map and
upstream provenance.

## Scope and background

To keep the formal claims transparent, the following questions lie outside the
scope of this repository:

* **Uniqueness of the critical temperature and sharpness of constants:** we do
  not prove $u = v$, monotonicity in temperature, or absence of re-entry on
  $(u, v)$, and the thresholds $897/2500$, $2^{3502}$, $c_0 = 1/(8 \times 10^{175})$,
  $91/1000$, $897/5000$, and $\eta_b$ are sufficient bounds rather than
  estimates of critical values.
* **Universal BKT scaling and canonical ensembles:** we do not establish the
  universal Nelson–Kosterlitz stiffness jump $2/\pi$, the critical exponent
  $\eta = 1/4$, convergence of $U_N$ as $N \to \infty$ in the algebraic phase,
  fixed-particle-number canonical ensembles, or identification of either static
  stiffness with a dynamical superfluid density.

Background references consulted for context (no external result is assumed as a
logical axiom):

* **V. L. Berezinskii (1972)**, *Destruction of Long-Range Order in
  One-Dimensional and Two-Dimensional Systems Possessing a Continuous Symmetry
  Group. II. Quantum Systems*, Sov. Phys. JETP **34**, 610–616.
* **J. M. Kosterlitz and D. J. Thouless (1973)**, *Ordering, metastability and
  phase transitions in two-dimensional systems*, J. Phys. C **6**, 1181–1203
  ([DOI](https://doi.org/10.1088/0022-3719/6/7/010)).
* **M. E. Fisher, M. N. Barber, and D. Jasnow (1973)**, *Helicity Modulus,
  Superfluidity, and Scaling in Isotropic Systems*, Phys. Rev. A **8**,
  1111–1124 ([DOI](https://doi.org/10.1103/PhysRevA.8.1111)).
* **J. Fröhlich and T. Spencer (1981)**, *The Kosterlitz–Thouless Transition in
  Two-Dimensional Abelian Spin Systems and the Coulomb Gas*, Commun. Math. Phys.
  **81**, 527–602 ([DOI](https://doi.org/10.1007/BF01208273)).
* **N. V. Prokof’ev and B. V. Svistunov (2000)**, *Two Definitions of
  Superfluid Density*, Phys. Rev. B **61**, 11282–11284
  ([DOI](https://doi.org/10.1103/PhysRevB.61.11282),
  [arXiv:cond-mat/9907203](https://arxiv.org/abs/cond-mat/9907203)).
* **C. Benassi, B. Lees, and D. Ueltschi (2016)**, *Correlation Inequalities
  for the Quantum XY Model*, J. Stat. Phys. **164**, 1157–1166
  ([DOI](https://doi.org/10.1007/s10955-016-1580-2),
  [arXiv:1510.03215](https://arxiv.org/abs/1510.03215)).
* **C. Benassi, J. Fröhlich, and D. Ueltschi (2017)**, *Decay of Correlations
  in 2D Quantum Systems with Continuous Symmetry*, Ann. Henri Poincaré **18**,
  2831–2847 ([DOI](https://doi.org/10.1007/s00023-017-0571-4),
  [arXiv:1612.02478](https://arxiv.org/abs/1612.02478)).
* **K. Misaki (2026)**, *Berezinskii–Kosterlitz–Thouless Transitions in the
  Two-Dimensional Quantum XY and Bose–Hubbard Models*, companion Lean 4
  formalization [`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
  ([Zenodo](https://doi.org/10.5281/zenodo.25569339)).

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.12+ (and `bubblewrap` plus
`con-ron` on Linux for [`scripts/compare.sh`](scripts/compare.sh)). Offline
manifest checking requires only Python 3:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

For full verification on a Linux x86-64 host, fetch the pinned Mathlib cache
once and run a single clean verification pass followed by dual-kernel
comparison:

```sh
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0 GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
./scripts/compare.sh
```

[`scripts/verify.sh`](scripts/verify.sh) audits package metadata, the canonical
Apache-2.0 license text, pinned dependency checkouts, `module` headers,
file-size and line-count limits, prohibited tokens, and import-graph
reachability; runs the independent exact rational Taylor-series check in
[`scripts/series.py`](scripts/series.py); performs a single clean build of all
572 buildable modules (`Challenge`, `Solution`, 137 `QXY/` modules, and 433
`Half/` modules) into a fresh output directory with zero warnings; checks
[`Axioms.lean`](Axioms.lean) on all twelve targets; and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit all 8,747 local
kernel declarations in `Solution` (6,804 theorems and 1,745 definitions) and
all 89 model declarations in `Challenge`. [`scripts/compare.sh`](scripts/compare.sh)
validates that [comparator.json](comparator.json) omits `external_kernels`,
writes a temporary configuration enabling `con-ron --jobs=2 --verified`, and
runs Lake Comparator inside `bubblewrap` so that both `con-ron` (60,116
exported declarations) and Lean's default kernel independently accept all
twelve targets. See [docs/Verification.md](docs/Verification.md) for measured
timings, memory usage, input fingerprints, and `PalomarSubmission` static-check
records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The 137
`QXY/` finite-volume and all-spin dichotomy modules (and the Hermitian
adaptation in `Half/Tangent.lean`, plus the base verification harness) are
adapted from the author's companion Apache-2.0 repository
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25569339)), with `QXY/ProductLimit.lean`
descending via `quantum-bkt-lean` from
[`square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean). All 433
`Half/` modules proving the spin-1/2 BKT transition, full-plane limit,
quantitative stiffness bounds, and strict separation of static stiffnesses are
new to this repository. The checks recorded here constitute a local
self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
