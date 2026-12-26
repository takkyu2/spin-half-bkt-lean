# Berezinskii–Kosterlitz–Thouless Transition and Distinct Static Superfluid Stiffnesses in the Two-Dimensional Spin-1/2 Quantum XY Model

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

## Abstract

We prove a fixed-temperature transition in the decay of equal-time correlations
for the two-dimensional square-lattice spin-1/2 quantum XY ferromagnet
(equivalently, hard-core lattice bosons at half filling). At every fixed
positive temperature the periodic two-point function has a full-plane limit
across all integer periods. Its axial inverse correlation length equals a mass
determined by finite-volume quarter-turn twists. Positive mass implies
exponential decay and vanishing static transverse response. Zero mass implies
an inverse-linear pointwise lower bound, a power-law upper bound, and a strict
positive separation between the ordered long-wavelength transverse response and
the upper limit of the uniform twist curvature on even tori. We prove zero mass
for every $\beta J \ge 2^{3502}$. The key low-temperature estimate bounds the
free energy of a quarter turn from below on rectangles of bounded aspect ratio
using single-time measurements in the quantum Gibbs state, odd-observable strip
propagation, and multiscale integer corrections to the measured angle
differences. All volume limits keep the coupling, temperature, and spin fixed.

This guide summarizes the mathematical route through the formal proof. The
[independent statements](../Challenge.lean) specify all quantifiers and
observables, and [Solution.lean](../Solution.lean) together with its imported
modules supplies the complete proofs.

## 1. Observables and main results

On the square torus $\Lambda_N = (\mathbb{Z} / N\mathbb{Z})^2$ of side
$N = n + 4 \ge 4$, we sum over all $2^{N^2}$ hard-core occupation states. Set
$S^+ = \lvert 1 \rangle\langle 0 \rvert$, $S^- = (S^+)^\dagger$,
$X = (S^+ + S^-) / 2$, and $Y = (S^+ - S^-) / (2\mathrm{i})$. For $J > 0$ let

$$
H
  = -J \sum_{\langle x, y \rangle} (X_x X_y + Y_x Y_y)
  = -\frac{J}{2} \sum_{\langle x, y \rangle} (S_x^+ S_y^- + S_x^- S_y^+).
$$

Each unordered nearest-neighbor bond occurs once in the sum. Write
$b = \beta J > 0$, $c = b/2$, and $\rho = b/4$. Each oriented hop in $-\beta H$
carries weight $c$, and each product of two equal $\pm 1$-eigenvalue Pauli
components on a bond carries weight $\rho$. The
[microscopic identities](../Half/Model.lean) establish the exact matrix
equality with `H 0 n (J/2)`, the hard-core operator algebra, the mean on-site
occupation $1/2$ in the full Gibbs trace, and the coupling rescaling to $b$.
The index `0` in `QXY` corresponds to spin $S = 1/2$.

For a real field $f$ on positively oriented bonds, weight the forward and
reverse hops on bond $e$ by $\exp(\pm \mathrm{i} t f_e)$, respectively, and
let $Z_N(t f)$ be the resulting heat trace. Put
$K_N(f) = -\partial_t^2 \log Z_N(t f)\vert_{t = 0}$. The trace is real and
strictly positive with vanishing first derivative at $t = 0$. When the field is
supported on one periodic seam with unit value, abbreviate the trace by
$Z_N(\theta)$ and set

$$
d_N = 1 - \frac{Z_N(\pi/2)}{Z_N(0)},
\qquad
U_N = -\left.\partial_\theta^2 \log Z_N(\theta)\right\vert_{\theta = 0} = \beta \Upsilon_N.
$$

On vertical bonds in column $x$, place the fields $\cos(q x) / N$ and
$\sin(q x) / N$ (and zero on horizontal bonds), and define $F_N(q)$ as the sum
of their two curvatures. The [physical response](../Half/Static.lean) satisfies
$F_N(0) = U_N$, $0 < d_N \le U_N \le b/2$, and $0 \le F_N(q) \le b/2$ for all
real $q$. The factor $1/N$ produces the curvature for a total twist across the
torus.

**Theorem 1 (fixed-temperature alternatives).** For each $b > 0$, the limit of
$G_N(z) = \langle S_0^+ S_z^- \rangle_{\beta, N}$ at fixed $z \in \mathbb{Z}^2$
exists across all integer periods $N \ge 4$; write it as $G(z)$. Let $D$ and
$R$ denote the $\ell^1$ and $\ell^\infty$ distances, using shortest periodic
representatives on $\Lambda_N$. Both $G_N$ and $G$ are strictly positive and
bounded above by $(1 + D)^{-\eta_b}$ with $\eta_b = [128(1 + b/2)]^{-1}$; in
particular $N^{-2} \sum_x G_N(x) \to 0$.

The axial inverse correlation length
$\mu(b) = \lim_{k \to \infty} -k^{-1} \log G(k, 0)$ exists and agrees with the
even-period twist mass. If $\mu(b) > 0$, then for every $0 < r < \mu(b)$ there
is a common constant $C_{b, r} > 0$ such that $G_N(x) \le C_{b, r} e^{-r R(x)}$,
$G(z) \le C_{b, r} e^{-r R(z)}$, and $U_N \le C_{b, r} N^2 e^{-r N} \to 0$ for
all $N \ge 4$. If $\mu(b) = 0$, then both $G_N$ and $G$ are bounded below by
$c_b / (1 + D)$ for a common $c_b > 0$, $U_N > 91/1000$ for every $N \ge 4$,
and $U_N \ge d_N > 897/5000$ for every even $N \ge 4$.

Moreover, there exist finite endpoints $897/2500 < u \le v \le 2^{3502}$ such
that $\mu(b) > 0$ on $(0, u)$, $\mu(b) = 0$ at $u$ and on $[v, \infty)$, and
every $s < v$ admits a positive-mass point $b \in (s, v) \cap (0, \infty)$.

**Theorem 2 (two static stiffnesses).** At each $b > 0$ and $q \in (0, \pi)$,
every sequence of periods $N_j \to \infty$ and allowed wave numbers $q_j \to q$
(meaning $N_j q_j \in 2\pi \mathbb{Z}$ eventually) gives the same monotone
limit $F_\infty(q)$, and the right limit
$T(b) = \lim_{q \downarrow 0} F_\infty(q) = \beta \Upsilon_{\mathrm{tr}} \in [0, b/2]$
exists. Throughout $\mu(b) = 0$,

$$
0 < \liminf_{N\text{ even}} U_N
  \le \limsup_{N\text{ even}} U_N
  < T(b),
\qquad
\liminf_{N\text{ even}} \bigl(F_N(2\pi / N) - U_N\bigr) > 0.
$$

Throughout $\mu(b) > 0$, there exists $C_b > 0$ such that
$\lvert F_N(q) - U_N \rvert \le C_b q^2$ for every $N \ge 4$ and every allowed
$q$; hence every joint limit with $N_j \to \infty$ and $q_j \to 0$ vanishes.
Consequently, $T(b) > 0$ if and only if $\mu(b) = 0$.

**Theorem 3 (quantitative low-temperature bounds).** For every $b \ge 2^{3502}$
and $c_0 = 1 / (8 \times 10^{175}) \ge 2^{-620}$,

$$
\liminf_{N\text{ even}} \frac{U_N}{b} \ge c_0,
\qquad
\frac{T(b)}{b} > c_0,
\qquad
\liminf_{N \to \infty} U_N \ge \frac{\log b}{5},
$$

together with $Z_N(\pi/2) / Z_N(0) \le e^{-2 c_0 b}$ for all sufficiently large
even $N$. The third lower limit without a parity restriction includes every odd
period.

## 2. Finite-volume criterion and the full plane

The [all-spin finite-volume theory](../QXY/Mass.lean) is invoked at spin index
$m = 0$ and hopping strength $c = b/2$. Let $\alpha \in (7/40, 9/50)$ be the
unique root of $[2(1 - \alpha)^2 - 1]^2 = \alpha(1 - \alpha)^2$ in that
interval. The twist mass

$$
\mu_{\mathrm{tw}} = \sup_{N \ge 4,\thinspace N\text{ even}} \frac{1}{N} \log\frac{\alpha}{d_N}
$$

is finite, nonnegative, and independent of the seam axis; the even-period rates
$-N^{-1} \log d_N$ and $-N^{-1} \log U_N$ converge to it. One has
$\mu_{\mathrm{tw}} = 0$ precisely when $d_N \ge \alpha$ for all even $N \ge 4$.
The positive-mass set is open in $b$ because a single strict finite-box
inequality suffices.

**Sharpened finite-box margins.** Retaining the negative square in the second
doubling step strengthens the zero-mass lower bounds. Writing $x = d_N$, let
$y$ be the quarter-twist deficit on the $2N \times N$ rectangle multiplied by
the ratio $Z_{2N, N} / Z_{N, N}^2$, and let
$Q = Z_{2N, 2N} / (Z_{N, N}^2 Z_{2N, N})$ be the
[product of the two doubling ratios](../QXY/RatioProduct.lean) (which differs
from $Z_{2N, 2N} / Z_{N, N}^4$ by one factor of $Z_{2N, N} / Z_{N, N}^2$). The
[cover estimates](../Half/Strict.lean) give

$$
2 y \le x^2,
\qquad
Q d_{2N} \le 2 y - y^2
$$

for even $N$. If $x \le 897/5000$, then the separate cover lower bound gives
$Q \ge 1785/10000$, contradicting $d_{2N} \ge \alpha > 179/1000$ under zero
mass. For arbitrary parity, $Q U_{2N} \le U_N$ combined with $U_N \le 91/1000$
gives $Q \ge 51/100$, again contradicting the even-period bound on $U_{2N}$.
Finally, the [diamagnetic bound](../Half/Kinetic.lean) $U_N \le b/2$ forces
$\mu(b) > 0$ for every $0 < b \le 897/2500$.

**From a seam to every lattice site.** A shell estimate for the current bounds
the decay of correlations outside a square, and folding across a site mirror
compares that exterior with the [axial correlation](../Half/Axis.lean), turning
the uniform lower bound on $U_N$ into an inverse-linear lower bound along the
coordinate axes. For a general displacement with shortest coordinates
$a, k > 0$ ($a + k \le N$), [two successive covers](../Half/Diagonal.lean)
separated by a fixed-site diagonal reflection yield

$$
G_N(a, k) \ge e^{-c \pi^2} G_{2N}(a + k, 0),
$$

giving $G_N(x) \ge c_b / (1 + D(x))$ across all directions and all periods with
a fixed temperature-dependent constant $c_b$ (`linearFloor b`).

**Full-plane limit and mass identity.** For a fixed pair of sites, averaging
$k$ translates separated by at least $k$ in a square of side $4 k^2$ together
with the Lebowitz four-point bound and the power-law upper bound makes the
[sample variance](../Half/Variance.lean) at most $k^{-1} + 8 k^{-2 \eta_b}$.
Two Schwarz comparisons relate this average to its expectation on every square
of side between $4 k^2$ and $16 k^2$. Along $k = 2^j$ the errors are summable,
giving the [all-period plane limit](../Half/Plane.lean) $G(z)$ and passing all
upper and lower bounds to $\mathbb{Z}^2$.

For the inverse correlation length, the exponential upper bound gives the lower
bound on $\liminf_k (-k^{-1} \log G(k, 0))$. Conversely, holding $k$ fixed and
propagating the shell obstruction $j$ times on the even torus of side
$2j(k + 1) + 4$ shows that $U_N \ge \alpha e^{-\mu_{\mathrm{tw}} N}$ prevents
$G(k, 0)$ from decaying faster than a constant multiple of
$e^{-\mu_{\mathrm{tw}} (k + 1)} / (k + 1)$. The
[logarithmic squeeze](../Half/CorrelationLength.lean) gives
$\mu = \mu_{\mathrm{tw}}$, with the full-plane limit taken first.

## 3. Quarter-turn free-energy estimate at spin one-half

Let $W_{L, M} = \log[Z_{L, M}(0) / Z_{L, M}(\pi/2)]$ on the $L \times M$ torus
with the seam normal to the side of length $L$. The key
[rectangle bound](../Half/EveryWidth.lean) states that for every fixed
$\rho = b/4 \ge 2^{3500}$ there exists $L_0(\rho)$ such that for all even
$L \ge L_0(\rho)$ and all integer heights $M$ with $M \le L \le 2M$,

$$
W_{L, M} \ge \frac{\rho}{10^{175}}.
$$

The proof links three layers while preserving the microscopic quantum Gibbs
weights: a real Pauli basis for the heat trace, a single-time measurement
distribution on tiled blocks, and a period-4 angle field built from those
outcomes.

### 3.1 Block magnetizations and small-amplitude suppression

Use one diagonal and one off-diagonal real Pauli matrix with eigenvalues
$\pm 1$. At the seam, a quarter turn exchanges the two components and negates
one sign; the [basis calculation](../Half/SpinSeam.lean) maps this back to the
Peierls phase. Reflection positivity on even rectangles yields a
[Gaussian bound](../Half/Gaussian.lean) on partition functions with bond
difference sources.

Choose a power of two $a$ satisfying $10^8 a \le \rho < 2 \cdot 10^8 a$. In
each $a \times a$ block, measure half of the sites along each axis and divide
each sum by $a^2$ to form the two-component vector $M_u$. The
[two input estimates](../Half/Measured.lean) on the untwisted tiled torus are

$$
\begin{aligned}
\Pr\bigl(\lVert M_u \rVert^2 \le 10^{-5}\text{ for all } u \in A\bigr)
  &\le \exp\bigl(-\rho \lvert A \rvert / 10^{25}\bigr), \\
\mathbb{E} \exp\Bigl(\sum_u s_u \bigl(M_u^i - M_{u + e}^i\bigr)\Bigr)
  &\le 2 \exp\Bigl(\frac{10^{21}}{\rho} \sum_u s_u^2\Bigr),
\end{aligned}
$$

for every block subset $A$, component $i$, positive lattice direction $e$, and
real weights $s_u$, uniformly over balanced site-to-axis assignments (and hence
for their uniform average).

To prove the first inequality, we filter the Gibbs state by a diagonal
contraction $e^f$ ($f \le 0$). A trace tangent inequality bounds the cost of
filtering by the negative log probability plus a sum of squared increments of
$f$ over transitions. Two-outcome weak measurements give local quadratic
inequalities in that state. On small patches (counting outgoing boundary bonds),
a Fourier comparison yields a positive lower bound on the low-frequency weight
([`Half/BoxLow.lean`](../Half/BoxLow.lean)), which dyadic scale ascent
([`Half/Amplitude.lean`](../Half/Amplitude.lean)) propagates up to side $a$
using cutoff $2^{80}$, initial patch side $2^{360}$, and measurement strength
$2^{-1700}$. Penalizing large measured amplitudes gives
[simultaneous small-amplitude suppression](../Half/Small.lean). For the second
inequality, intra-block and inter-block flows transport the mask-difference
weights and apply the same trace tangent estimate.

### 3.2 Odd observables on strips

A finite-mesh transfer representation with disjoint hops at each tick recovers
the matrix exponential at fixed volume. Although finite-mesh real transfer
matrices can carry signed entries, reflection of products and traces of even
powers yield nonnegative measured weights in the continuous-time limit.

For reflection-odd insertions, the linear term in the transfer operator is
skew-symmetric. The [odd improvement lemma](../Half/Improve.lean) upgrades a
bound $y^3 + D t^2$ on the normalized log operator norm (for $0 < t \le 1$,
$0 \le y \le 10^{-6}$, $0 \le D \le 1$) to $(D + 10^5 y) t^2$. Writing left and
right test vectors as $w \pm t z$, comparing expansions at $t$ and $y$ for
$t < y$ retains a fourth-order remainder multiplying $\lVert z \rVert^2$, while
for $t \ge y$ the constant term costs at most $y t^2$. Choosing
$y_i = 10^{-8} (9/10)^i$ across dyadic height doublings makes the increments to
the quadratic coefficient summable.

Angles are measured modulo $4$. At a zero block vector a uniform four-valued
auxiliary label chooses an angle; at antipodal vectors a pair of endpoint bits
chooses the sign of the half turn equivariantly under reflection, making the
horizontal angle jump odd under reflection including ties. Away from small
starting amplitudes ($\lVert u \rVert^2 \le 10^{-5}$), the map
$u \mapsto u / \max(\lVert u \rVert^2, 10^{-5})$ obeys a
[two-point bound](../Half/Directions.lean) controlling the linearization error
quadratically. A dyadic expansion of the varying coefficients, the measured
gradient bounds, and the [strip argument](../Half/Angular.lean) yield an
exponential-moment bound for angle jumps controlled by moving-window squared
sums.

### 3.3 Multiscale integer corrections and sparse residual charges

For period-4 angle jumps $A$, the lattice curl around each face satisfies
$\mathrm{curl}\, A = 4 Q$ with integer $Q$ and $\lvert Q \rvert \le 2$. At
stage $k$, a local equivariant matching rule pairs opposite residual charges
and transports their common absolute charge along two-segment coordinate paths,
modifying $A$ by four times an integer edge field $I_k$. The
[curl identity](../Half/Residue.lean) gives
$\mathrm{curl}(A - 4 \sum_{j < k} I_j) = 4 Q_k$. All auxiliary matching bits
are summed out.

In block units, set $h_k = 2^{8(k + 20)}$. The
[induction statement](../Half/Tiers.lean) asserts that on dyadic $m \times \ell$
tori with $m, \ell \ge h_k$, for every family $A$ of faces mutually separated
by more than $h_k$ in the periodic $\ell^\infty$ metric,

$$
\Pr\bigl(Q_k(i) \ne 0\text{ for all } i \in A\bigr)
  \le \exp\left(
    1000 \rho \left(\frac{m}{\ell} + \frac{\ell}{m}\right)
    - \left(\frac{\rho}{10^{100}} + 10^{30} k\right) \lvert A \rvert
  \right).
$$

For early stages ($10^{30} k \le \rho / 10^{100}$), any initial charge forces a
nearby small-amplitude block or large gradient. For later stages, set
$j = \lfloor k / 8192 \rfloor$; estimates at stages strictly below $j$ yield a
[uniform quadratic bound for the corrected field](../Half/FullField.lean) at
stage $j$. The strong induction step ([`Half/VortexBound.lean`](../Half/VortexBound.lean))
splits surviving charges into three events: (i) a nearby opposite pair missed
all matching trials (bounded by flipping disjoint label bits), (ii) a crowded
neighborhood contains many separated stage $j$ charges (bounded by the stage $j$
inductive hypothesis), or (iii) many clean annuli surround each surviving
charge with a common enclosed sign, where discrete summation by parts gives
circulation at least $4$ per annulus on disjoint supports controlled by the
stage $j$ quadratic bound.

### 3.4 Return to the twisted partition function

Measured weights are normalized by the untwisted denominator $Z_{L, M}(0)$ even
when the quarter-turn seam is present. On rectangles aligned with the terminal
scale, transfer estimates import the sparse-family bound to a
[terminal event](../Half/Terminal.lean): the total weight with any interior
residual charge in the working strip is at most $e^{-\rho}$. On the charge-free
complement, horizontal circulations agree across all rows and equal $1 \pmod 4$
by the quarter turn, so both signs are tested by a constant horizontal field.

The [angular budget](../Half/AngularBudget.lean) uses source strength
$\rho / (10^{171} m)$ and squared amplitude $\rho / (10^{185} m)$ (with $m$ the
width in blocks), and Hölder weights sum the integer layers, yielding an
[aligned partition-function ratio](../Half/Aligned.lean) at most
$\exp(-\rho / 10^{174})$. Finally, comparing even powers of the transfer matrix
at two widths without assuming eigenvalue positivity
([`Half/RatioChange.lean`](../Half/RatioChange.lean)) keeps the relative
rounding remainder below $1 / (2k)$ at stage $k$, proving the rectangle bound
$W_{L, M} \ge \rho / 10^{175}$ for all sufficiently large even widths $L$ and
arbitrary (possibly odd) heights $M$ with $M \le L \le 2M$.

## 4. From quarter-turn work to stiffness and endpoints

To pass from $t = \pi/2$ back to $t = 0$, fold the torus into a two-leg basis
where mirror-fixed sites stay single and internal contractions preserve the
cone of nonnegative polynomials in $\cos(t/2)$
([`Half/ArcCoins.lean`](../Half/ArcCoins.lean)). Termwise comparison in the
exponential limit yields, for $\cos(t/2) \ge 1/2$,

$$
\frac{Z_{L, M}(t)}{Z_{L, M}(0)}
  \le \exp\bigl(-2 (1 - \cos(t/2))\, W_{L, M}\bigr).
$$

Comparing curvatures at $t = 0$ gives $U_{L, M} \ge W_{L, M} / 2$. Combining
this with a double cover along the first coordinate
([`Half/ArcCurvature.lean`](../Half/ArcCurvature.lean)) yields
$U_{L, M} \ge R_{L, M} W_{2L, M}$ with $R_{L, M} = Z_{2L, M}(0) / Z_{L, M}(0)^2 \ge e^{-2 W_{L, M}} \ge e^{-4 U_{L, M}}$.
On squares of arbitrary parity $N$,

$$
U_N \ge \frac{W_{N, N}}{2},
\qquad
U_N \ge e^{-4 U_N} W_{2N, N}.
$$

Setting $d = 1 / (4 \times 10^{175})$ and $b \ge 2^{3502}$, the first bound
gives $U_N \ge d b / 2 = c_0 b$ on all sufficiently large even squares, forcing
$\mu(b) = 0$. The second bound gives $U_N \ge d b\, e^{-4 U_N}$ on all
sufficiently large squares (odd and even alike). Since $d^6 b \ge 1$ and
$\log b \ge 840$, taking logarithms and using $\log U_N \le U_N / 8 + 6$ yields
the [all-period lower bound](../Half/ArcRay.lean) $U_N \ge (\log b) / 5$.

Finally, because $\lbrace b > 0 : \mu(b) > 0 \rbrace$ is open, contains
$(0, 897/2500]$, and is disjoint from $[2^{3502}, \infty)$, taking the right
endpoint $u$ of its initial interval and the supremum $v$ of the entire set
gives [the two endpoints](../Half/Phases.lean) $897/2500 < u \le v \le 2^{3502}$
without assuming connectedness or temperature monotonicity.

## 5. Order of limits and strict stiffness separation

The [finite-time dimer representation](../Half/Ribbon.lean) assigns a net
signed current to each bond whose second moments converge at fixed volume to
the [Peierls curvatures](../Half/Second.lean), using fourth moments from real
tilts to control difference quotients. By current conservation, the sum across
every horizontal cut equals the integer winding, whose variance is $U_N$, while
weighting columns by $\cos(qx)/N$ and $\sin(qx)/N$ yields $F_N(q)$.

**Finite-volume gap at $\mu(b) = 0$.** On even tori, replace the Fourier wave
at $q = 2\pi / N$ by a staircase field constant on adjacent column pairs to
exploit nonpositive cross covariances between distinct pairs. Using winding
quantization and $U_N > 1/10$, three consecutive bands of equal width give a
strictly positive lower bound on a sine correlation; iterated Schwarz
inequalities propagate it to separated bands with two independently adjustable
gaps covering every sufficiently large even period
([`Half/GapScale.lean`](../Half/GapScale.lean)). Explicitly, taking
$r = 2^j \ge \max(8, c, 15360 (2\pi)^2 e)$, $m = 3j$,
$B = (c + 2) \exp(2 c (\pi/2)^2 r^3)$ ([`Half/Normalize.lean`](../Half/Normalize.lean)),
$s = 2\pi / (80 r^3)$, $a_0 = s^2 / B$, and $a_{k + 1} = a_k^2 / B$, the
staircase excess over $U_N$ is at least $a_m^2 / B^2$ for all even
$N \ge 24 \cdot 2^m$. Restoring the Fourier profile at $q = 2\pi/N$ costs at
most $c(2q + q^2)$ ([`Half/Mode.lean`](../Half/Mode.lean)), giving $\epsilon_b > 0$
such that for all sufficiently large even $N$,

$$
F_N(2\pi / N) \ge U_N + \epsilon_b
$$

([`Half/Separation.lean`](../Half/Separation.lean)), prior to taking any
thermodynamic limit of current correlations.

**Ordered nonzero-momentum limit and separation.** Three estimates control the
thermodynamic limit $F_N(q_N) \to F_\infty(q)$ at fixed $q \in (0, \pi)$
without assuming joint absolute summability:

1. *Replica clustering and local covariances.* Replicating the torus and
   interpolating separated bond-phase changes yields a clustering bound from a
   logarithmic plateau potential ([`Half/Island.lean`](../Half/Island.lean)),
   which gives convergence of two-bond characteristic functions and, via
   uniform fourth moments, the [local current covariance limit](../Half/Local.lean).
2. *Longitudinal summation.* A separated-band estimate, convexity at even
   separations, and Schwarz interpolation to adjacent lengths produce a $-3/2$
   envelope from both ends of the torus, giving convergence of the
   [longitudinal marginal sum](../Half/Marginal.lean) at each fixed transverse
   displacement.
3. *Oscillatory transverse tail.* In the real eigenbasis of the transverse
   transfer matrix, interior contributions from two skew current insertions
   have nonnegative weights multiplying $-\lambda^{i - 1} \sigma^{N - 1 - i}$
   with eigenvalues of arbitrary sign. Multiplying the oscillatory sum by
   $\lambda^2 + \sigma^2 - 2 \lambda \sigma \cos q$ cancels the interior and
   leaves boundary terms only. For $q \in (0, \pi)$, $l \ge 1$, and
   $2(2l + 1) \le N$, the [tail error](../Half/Range.lean) after retaining
   displacements $0, \pm 1, \dots, \pm 2l$ is at most
   $4 (c + 1) \exp(2 c (\pi/2)^2) / [(l + 1)(1 - \lvert \cos q \rvert)]$,
   uniformly on compact subintervals of $(0, \pi)$ and for both parities.

Together these yield sequence-independent convergence
$F_{N_j}(q_j) \to F_\infty(q)$ ([`Half/Thermodynamic.lean`](../Half/Thermodynamic.lean)).
On even tori, $(\lambda^2 - \sigma^2)(\lambda^N - \sigma^N) \ge 0$ implies
[monotonicity](../Half/Rational.lean) in allowed momenta in $(0, \pi)$, which
passes to $F_\infty(q)$, so $T(b) = \inf_{0 < q < \pi} F_\infty(q)$. For any
fixed $q \in (0, \pi)$, approximating allowed momenta eventually exceed
$2\pi / N$, giving $F_\infty(q) \ge \limsup_{N \text{ even}} U_N + \epsilon_b$
and hence the [strict separation](../Half/LongWave.lean)
$\limsup_{N \text{ even}} U_N < T(b)$.

**Massive phase.** For two vertical bonds in distinct columns ($x \ne 0$),
mixed derivatives have no contact term. Rotating the complex Peierls tilt to a
real tilt reverses the sign of the second derivative; applying the two-current
bound to both Duhamel time orderings together with exponential two-point decay
([`Half/CrossKubo.lean`](../Half/CrossKubo.lean)) gives
$\lvert \gamma_N(x, y) \rvert \le A e^{-r(\lvert x \rvert_N + \lvert y \rvert_N)}$.
The $x = 0$ column cancels in $F_N(q) - F_N(0)$, and for allowed wave numbers
$\lvert \cos(q x) - 1 \rvert \le q^2 \lvert x \rvert_N^2$
([`Half/SmallMomentum.lean`](../Half/SmallMomentum.lean)). Summing the
exponential envelope ([`Half/CurrentEnvelope.lean`](../Half/CurrentEnvelope.lean))
yields $\lvert F_N(q) - U_N \rvert \le C_b q^2$ uniformly in $N$ and allowed
$q$, forcing every joint limit with $q_j \to 0$ to vanish
([`Half/HighResponse.lean`](../Half/HighResponse.lean)).

## 6. Relation to prior work

The references cited in [README.md](../README.md) and
[formalization.yaml](../formalization.yaml) provide mathematical and physical
background only; no result from the literature is added as a logical axiom.
Details of the adapted `QXY/` library from
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean) and the 433
new `Half/` modules are recorded in [docs/Modules.md](Modules.md).
