# Reading the weighted Bochner–Riesz proof

Start with [the four statements](Stein/Statements.lean) and [their definitions](Stein/Definitions.lean). [Theorems.lean](Stein/Theorems.lean) applies the common construction to each symbol. [The claim map](CLAIM_MAP.tsv) gives the numbering in [version 1](https://doi.org/10.5281/zenodo.25736694).

The comments above the compared theorems summarize their hypotheses. For exact conditions, including the order thresholds inside `Loss`, read the statements and their definitions. Comments on supporting lemmas are short descriptions and may omit hypotheses. What is proved is the Lean statement below each comment.

## The one outside input

Each of the four statements takes `CFKOZZ C c₀` as a hypothesis. This records, for given constants C and c₀, the arithmetic properties in Proposition 2.3, from Cairo, Fenves, Kovač, Oliveira, Zakharov and Zhang, [Power loss for the local Mizohata–Takeuchi estimate on smooth hypersurfaces](https://arxiv.org/abs/2611.22465v1), Proposition 4.1. The Lean proof does not establish existence of the arithmetic configurations. There are no custom axioms or assumed computations.

For fixed C > 1 and c₀ > 0 the input supplies configurations at k = 2^j for every integer j ≥ 1. Write H = C^k. The real set A and planar set B are finite, nonempty and contained in [−1, 1] and [−1, 1]² respectively. Distinct points of A are at least 1/H apart. Each closed interval of length 1/H catches at most L values of τ − 2sb, counted over points (b, τ) of B, for every real slope parameter s. The factor L lies between 1 and exp(c₀ k). The energy E counts ordered pairs of elements of A × B, including diagonal pairs, with the same value of (a + b, a² + τ). Its lower bound is 2^k L |A| |B|.

Using fixed constants as parameters permits the same α = log 2 / log C in every dimension and for every patch. Finiteness follows from separation and the strip bound in the bounded boxes. The quotient in the cited result needs nonempty sets, and a strip through any point then forces L ≥ 1. The upper bound on L records the cited exponential estimate. The argument below does not need its rate.

## From the arithmetic to the weight

* [Energy](Stein/Energy.lean), [Growth](Stein/Growth.lean) and [Consequences](Stein/Consequences.lean) give the two collision counts and force C ≥ 4, so 0 < α ≤ 1/2. The strip estimate gives |B| ≤ 3HL. The off-diagonal count also gives |A| ≤ 3H at the scales used here.
* [Bumps](Stein/Bumps.lean) constructs a smooth nonnegative window with nonnegative Fourier transform. [Spacing](Stein/Spacing.lean) sums the decay over unit intervals. [Xray](Stein/Xray.lean) uses this estimate on lines with a large vertical component. A large horizontal component instead gives a short intersection with the support. The result controls the integral along every line and the total mass.
* [Separation](Stein/Separation.lean) slices an oriented box along its longest side. [WeightCost](Stein/WeightCost.lean) and [RightSide](Stein/RightSide.lean) turn the line bound into an integrated bound uniform in s ≥ 1. In particular, the factor (|B|/L)^(1 − 1/s) costs at most 3 H^(1 − 1/s).

The oriented boxes use a unit cube parametrization. [Rigid](Stein/Rigid.lean) identifies the supremum with the ordinary averages over rigid images of nondegenerate boxes. A unit interval parametrizes centered segments. [Maximal](Stein/Maximal.lean) passes to thin boxes and proves measurability for the weights used here. [Reverse](Stein/Reverse.lean) proves the factor 2n in the other direction in dimension n ≥ 2 for continuous nonnegative compactly supported weights by contracting a convex set toward a point in it.

## The common Fourier construction

Read [Construction](Stein/Construction.lean) for the order of the estimates. The input has horizontal dimension d = n − 1. Each frequency packet has horizontal scale 1/Y. Its vertical scale relative to the graph is proportional to 1/T, since `freq` multiplies the vertical displacement by T/10. The weight is centered at vertical coordinate 10T. In [Packet](Stein/Packet.lean), `freq` describes the uncut frequency data, `phys` its inverse transform and `trunc` the test function after spatial restriction.

* [Inversion](Stein/Inversion.lean) proves the pointwise identities by separating the last coordinate. [Laplace](Stein/Laplace.lean) evaluates the vertical main term by analytic continuation and dominated convergence. [LaplaceBounds](Stein/LaplaceBounds.lean) bounds its positive amplitude. [Vertical](Stein/Vertical.lean) controls the difference from that term.
* [KernelBound](Stein/KernelBound.lean) expands the weighted square and keeps the nonnegative contributions from collisions. [KernelModel](Stein/KernelModel.lean) controls phase differences on those pairs using the slope bound and a Taylor expansion along one curved axis. [Profiles](Stein/Profiles.lean) proves disjointness and the exact integrals for the individual packets and their sum.
* [Tangent](Stein/Tangent.lean) chooses the axis by Hessian symmetry and constructs a global extension agreeing with the graph on a smaller patch. [DomainModel](Stein/DomainModel.lean) keeps the epigraph exact when taking a Borel representative. For convex bodies, [Gauge](Stein/Gauge.lean) supplies the local symbol estimate for both powers of the gauge. [SphereModel](Stein/SphereModel.lean) supplies the fourth-order error on the sphere.
* [Scales](Stein/Scales.lean) uses h = u H^(−η), Y = 2H/h and T = H/h². The sphere has u = 1/4 and η = 1, hence 21T = 336H³. The finite regularity case has η = 2/β. A sufficiently small fixed u allows η = 1 in the smooth case.

## Why a first derivative suffices

The proof uses the exact graph phase also on a patch of finite regularity. It leaves the positive vertical coefficient at the base point in the main term. Its variation is part of the error. This avoids a frequency shift and the repeated integration by parts of the paper. [WaveRegularity](Stein/WaveRegularity.lean) obtains smooth physical tests by integrating plane waves over a compact graph. Physical differentiation only multiplies the integrand by powers of the bounded graph coordinates.

[Plancherel](Stein/Plancherel.lean) identifies the integral inverse transform with its square-integrable counterpart for integrable, square-integrable data. This covers discontinuous bounded symbols. [Moment](Stein/Moment.lean) bounds the horizontal second moment using one frequency derivative. In [InputMass](Stein/InputMass.lean), the slope bound makes that derivative cost at most a constant times Y, since 2Th = Y. Writing V = 1/(Y^d T), the input mass is bounded by a constant times |A| V. Cutting it off at horizontal distance comparable to T costs at most a constant times |A| V/H² in squared norm.

The main weighted square is bounded below by a positive constant times E V T^(−2δ). After multiplication by the weight bound |B|², the relative cutoff error is at most a constant times (|B|/L) H^(−2−α) T^(2δ). The order condition gives 2pδ < α for p = 1 + 2η, and T is a fixed multiple of H^p. Thus the relative error is at most a constant times 1/H. The vertical error obeys the same bound using |A| ≤ 3H. [Comparison](Stein/Comparison.lean) and [Absorption](Stein/Absorption.lean) combine these inequalities before choosing s.

[Reduction](Stein/Reduction.lean) derives the claimed ratio. [Interpolation](Stein/Interpolation.lean) brackets each large radius between consecutive radii on the sequence, halving the exponent. The witnesses require a positive output and integrability on the right. [Consequences](Stein/Consequences.lean) also derives failure for any proposed finite constant.

## Verification

Mathlib supplies the analysis, measure theory, differentiability, Fourier transform and convexity infrastructure. The proof files import the pinned Mathlib modules directly. No separate proof library is required.

The challenge repeats the definitions and leaves four proof bodies open. The solution imports their proved counterparts. The check script compares the hashes of the statement files, checks the four axiom reports and runs Lake Comparator. Comparator checks the formal declarations against each other. Matching them with the paper requires reading the definitions above. The default command uses Lean's kernel. The additional independent checks use the same solution export. Lean's native replay checks the library modules, while lean4lean, nanoda, con-leche and con-ron check exported proof terms. To request the bundled external checkers, run `./scripts/check.sh --paranoid`. The standalone nanoda 0.4.32 executable is separate from the bundled version.
