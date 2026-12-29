# Stein's (1979) Weighted Bochner–Riesz Conjecture Is False for Small Orders in Every Dimension Above One

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PRDFK.MBCSN  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25736694  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25736693

## Abstract

In 1979 Stein asked whether the ball multiplier and the Bochner–Riesz means $`S^\delta`$, defined by $`\widehat{S^\delta f}(\xi)=(1-|\xi|^2)_+^\delta\,\widehat f(\xi)`$, satisfy the weighted inequality $`\int|S^\delta f|^2w\lesssim\int|f|^2Mw`$ for all weights $`w\ge0`$, where $`Mw(x)`$ is the supremum of the averages of $`w`$ over all line segments centered at $`x`$. We prove that in every dimension $`n\ge2`$ this inequality is false for all sufficiently small orders $`\delta\ge0`$, and that it fails by a power of the scale. For the ball multiplier ($`\delta=0`$) Zhang (2026) obtained a logarithmic loss, and left the problem for positive orders open. More precisely, there is an absolute constant $`\alpha_0\in(0,1/2]`$ such that for $`0\le\delta<\alpha_0/6`$ and every large $`R`$ there are nonzero smooth functions $`f`$ and $`w\ge0`$, supported in the ball of radius $`R`$, for which the left side is at least $`c(n,\delta)\,R^{(\alpha_0-6\delta)/6}`$ times the integral on the right. The constant $`\alpha_0`$ comes from an arithmetic construction of Cairo, Fenves, Kovač, Oliveira, Zakharov, and Zhang (2026), the only external input of the proof. The inequality remains false when $`Mw`$ is replaced by $`(M(w^s))^{1/s}`$ with $`s>1`$ close to $`1`$, whereas for $`\delta=0`$ and every $`s>1`$ it is true in dimension one and for the multipliers of convex polytopes. A power loss also occurs for the multiplier of every measurable set that agrees locally with one side of a $`C^{2,\beta}`$ graph, $`0<\beta\le1`$, whose second fundamental form is nonzero at some point, and for the Bochner–Riesz multipliers of small order of every compact convex body that contains the origin in its interior and has such a boundary patch.

## Contents

- `paper/stein_weighted_bochner_riesz_v1.pdf`: the paper (v1, 20 pages).
- `paper/stein_weighted_bochner_riesz_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of all four main results (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_stein_weighted_bochner_riesz/tree/main/lean

**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All four main results of version 1 of the paper (`Stein.theorem_1_1`, `Stein.corollary_1_2`, `Stein.theorem_1_3a`, and `Stein.theorem_1_3b`) are formally proved in Lean 4, conditional solely on one cited external theorem from the literature: the arithmetic configuration theorem of Cairo, Fenves, Kovač, Oliveira, Zakharov, and Zhang ([arXiv:2611.22465v1](https://arxiv.org/abs/2611.22465v1), Proposition 4.1; Proposition 2.3 in the paper), entered as the explicit typed theorem hypothesis `CFKOZZ C c₀`. There are four conditional statements and zero unconditional statements in the comparison; no step of this paper's own deduction is assumed, no custom Lean axioms are introduced, and no computer check is assumed.

Lean 4 and nanoda checked the proofs, and `lake comparator` matched the four theorems to their formal statements in `lean/RegistryChallenge.lean`. All proofs use only Lean's three standard axioms. See [the Lean README](lean/README.md), [the proof guide](lean/WHAT_TO_READ.md), and [the claim map](lean/CLAIM_MAP.tsv) for full details.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_stein_weighted_bochner_riesz/

## License

- The paper (`paper/`) and our Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies (including Lean 4 and Mathlib) retain their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stein_weighted_bochner_riesz/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_stein_weighted_bochner_riesz/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:23:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stein_weighted_bochner_riesz/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_stein_weighted_bochner_riesz/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (67 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 05:34:31 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 05:34 UTC`)
- **`lean_v1_rev2`** — [`timestamps/lean_v1_rev2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_stein_weighted_bochner_riesz/blob/main/timestamps/lean_v1_rev2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1_rev2/SHA256SUMS.txt`](https://github.com/david44hello/paper_stein_weighted_bochner_riesz/blob/main/timestamps/lean_v1_rev2/SHA256SUMS.txt) (67 files: Lean 4 formalization, rev 2) | RFC 3161 (DigiCert): `2026-12-29 06:19:05 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 06:19 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
