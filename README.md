# Remeslennikov's (1976) Conjecture Proved; Finite Quotients Uniquely Identify Free Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25317712](https://doi.org/10.5281/zenodo.25317712)  
**Hexagon:** [hexagon:2612.03296](https://hexagonmath.org/2612.03296)

This repository contains the frozen manuscript ([`paper/profinite_rigidity_free_groups_v2.pdf`](paper/profinite_rigidity_free_groups_v2.pdf), `v2`), public LaTeX source ([`paper/profinite_rigidity_free_groups_v2.tex`](paper/profinite_rigidity_free_groups_v2.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Remeslennikov's (1976) Conjecture Proved; Finite Quotients Uniquely Identify Free Groups*.

## Summary

We prove Remeslennikov's conjecture for free groups: if a finitely generated residually finite group and a free group have the same finite quotients, then they are isomorphic. No finite presentation, subgroup separability, or geometric hypothesis on the competing group is required. Passing to a finite-index subgroup, we build an acylindrical HNN extension of a finite-rank free group in which both edge maps identify free factors. To rule out nonfree splittings, we use boundary geometry of hyperbolic one-ended factors to control compactly supported cohomology over an edge group. We then form a correspondence between marked representation varieties and apply Hrushovski's twisted Lang–Weil theorem to detect any nonzero group-ring cohomology class in a finite-dimensional module over a finite field. The deduction of the main results from the stated inputs is verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/profinite_rigidity_free_groups_v2.pdf` | Frozen `v2` manuscript PDF (20 pages) |
| `paper/profinite_rigidity_free_groups_v2.tex` | Public LaTeX source for `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`PRF`, `14` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `19` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`14` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `19` mapped declarations; `12` rows kept in paper; `0` custom axioms):** The group-theoretic steps of the proof and the deduction of Theorems A and B from the geometric results of Sections 3–8 (which are not formalized except as listed here) are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`. Unconditional Lean proofs cover equations `(1)` and `(2)` over finite fields, the small-rank and residual-finiteness steps, the Eilenberg swindle of Proposition 7.1, the coordinatewise Frobenius action of Section 8, the Euler-characteristic and `H²(W, M) = 0` vanishing for the HNN extension `W`, and rank recovery. Conditional proofs cover Lemma 5.1, the final step of Lemma 5.2 (given `[JZ, Theorem 1.1]`), the passage from Propositions 7.1 and 8.1 to Theorem B, and the assembly of Theorem A from four explicit inputs (`[JZ, Theorem 1.1]`, Stallings' theorem `[S]`, the splitting of Sections 3–6, and Propositions 7.1 and 8.1).

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check (`nanoda 0.4.32`), see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
