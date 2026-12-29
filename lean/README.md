<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given one cited theorem from the literature (listed below, zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms have the stated types. | Passed |
| nanoda | An independent proof checker verified the exported solution. | Passed |
| Comparator | The four theorems match their formal statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stein_weighted_bochner_riesz/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Stein's (1979) Weighted Bochner–Riesz Conjecture Is False for Small Orders in Every Dimension Above One

Dave Goel · [Paper](https://doi.org/10.5281/zenodo.25736694) · [Repository](https://github.com/david44hello/paper_stein_weighted_bochner_riesz) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

## Scope

All four statements in [Statements.lean](Stein/Statements.lean) use the same explicit hypothesis, `CFKOZZ C c₀`. It states the conditions of Proposition 2.3 for fixed C and c₀, from the arithmetic configuration theorem of Cairo, Fenves, Kovač, Oliveira, Zakharov and Zhang ([arXiv:2611.22465v1](https://arxiv.org/abs/2611.22465v1), Proposition 4.1). The existence of those configurations is not proved here. The [definitions](Stein/Definitions.lean) specify the separation, strip occupancy, and parabolic energy requirements.

There are **four conditional statements and zero unconditional statements** in the comparison. No step of this paper’s deduction is assumed. No computer check is used as a hypothesis. Each proof uses only Lean’s three standard axioms.

Write α = log 2 / log C. Lean derives 0 < α ≤ 1/2 from the arithmetic hypothesis. In each case n ≥ 2, δ ≥ 0, and s ≥ 1. The quantitative statement for degree p applies when

    b = α − 2pδ − (1 − 1/s) > 0.

For every sufficiently large radius R there are nonzero smooth functions f and w with compact support in the open ball of radius R, with w nonnegative. Write T_m for the multiplier with symbol m and M for the specified maximal operator. The left side is strictly positive and the input integral is finite. The bound is

    ∫ |T_m f|² w ≥ c R^(b/(2p)) ∫ |f|² (M(w^s))^(1/s).

Both integrals use Lebesgue measure on the same Euclidean space. The positive constant c and the starting radius are independent of s. The power doubles to b/p at radii κ C^(pk) for all sufficiently large k = 2^j with j ≥ 1.

| Paper result | Lean declaration | Operators and hypotheses |
| --- | --- | --- |
| Theorem 1.1 | `Stein.theorem_1_1` | Euclidean Bochner–Riesz means with p = 3 and κ = 336 against the oriented-box maximal function. Order zero is the open ball multiplier. |
| Corollary 1.2 | `Stein.corollary_1_2` | The same losses for the centered-line maximal function, with a strict counterexample for every proposed constant. This includes s = 1 for 0 ≤ δ < α/6, and δ = 0 for 1 ≤ s < 1/(1 − α). |
| Theorem 1.3(a) | `Stein.theorem_1_3a` | The indicator of any Lebesgue measurable set agreeing locally, in rigid coordinates, with the given curved strict epigraph (t > φ(x)). Here δ = 0. |
| Theorem 1.3(b) | `Stein.theorem_1_3b` | For compact convex bodies containing zero in their interior, with such an interior epigraph, the positive part of one minus the gauge or its square, raised to order δ. |

The oriented-box assertion in Corollary 1.2(2) is covered by `Stein.theorem_1_1`. The additional comparison in `Stein.corollary_1_2` gives M w ≤ M_rect w ≤ 2n M w in dimension n ≥ 2 for continuous nonnegative weights of compact support. Lemma 2.1 in the paper also treats weights without compact support.

In Theorem 1.3 the graph has horizontal tangent and nonzero Hessian at the base point. For a twice continuously differentiable graph with β-Hölder second derivative, 0 < β ≤ 1, take p = 1 + 4/β. For a smooth patch take p = 3. Both parts include the line and box versions and the sequence estimate with some κ ≥ 1, which may depend on C, c₀, the set, dimension, patch, β, order and choice of gauge power. At δ = 0 the symbol is zero wherever the base of the positive power is nonpositive.

The proof uses a second-moment estimate in place of Lemma 2.6. This package omits that separate nonstationary-phase lemma, the comparisons with the strong, Hardy–Littlewood and tube maximal operators, the historical results quoted in the introduction, and the discussion in Remark 4.1 of scaling constraints, monotonicity in δ, the positive range δ > (n − 1)/2, the critical order and open questions.

## Verification

Install [Lean through elan](https://lean-lang.org/install/) and have Git, Bash, Python 3, and `sha256sum` available. From this folder run

```bash
./scripts/check.sh
```

The toolchain and Mathlib are pinned to v4.37.1. The command verifies the statement checksums, builds the library, reports axiom dependencies and runs Lake Comparator. Success ends with `PASS Stein`. The default command runs the Lean kernel. The additional check with nanoda used a separate run of Comparator. To run the bundled external checkers, use `./scripts/check.sh --paranoid`.

The four open bodies in [RegistryChallenge.lean](RegistryChallenge.lean) are the independent comparison targets. The [solution](RegistrySolution.lean) imports the proved declarations. No proof body is left open in the solution or its imports.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
