# Remeslennikov's (1976) Conjecture Proved; Finite Quotients Uniquely Identify Free Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25317712](https://doi.org/10.5281/zenodo.25317712)  
**Hexagon:** [hexagon:2612.03296](https://hexagonmath.org/2612.03296)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Remeslennikov's (1976) Conjecture Proved; Finite Quotients Uniquely Identify Free Groups*.

## Summary

We prove Remeslennikov's conjecture for free groups (Kourovka Notebook Problem 5.48, 1976): if a finitely generated residually finite group and a free group have exactly the same finite quotients, then they are isomorphic, with no finite presentation, subgroup separability, or geometric hypothesis assumed on the competing group. The proof extracts a finite-index acylindrical HNN splitting over a free edge group identifying free factors on both sides, then detects cohomological dimension two with finite-field coefficients using boundary connectedness, stabilization, and a twisted Lang–Weil correspondence between marked representation varieties.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/profinite_rigidity_free_groups_v201.pdf` | Frozen `v201` manuscript PDF (16 pages) |
| `paper/profinite_rigidity_free_groups.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`PRF`, `14` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `19` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`14` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `19` mapped declarations; `12` rows kept in paper; `0` custom axioms):** The group-theoretic steps of the proof and the deduction of Theorem A from the geometric results of Sections 3–8 (which are not formalized) are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`. Unconditional Lean proofs cover equations (1) and (2) over finite fields, the small-rank and residual-finiteness steps, the Eilenberg swindle of Proposition 7.1, the coordinatewise Frobenius action of Section 8, the Euler-characteristic and `H²(W, M) = 0` vanishing for the HNN extension `W`, and rank recovery. Conditional proofs cover Lemma 5.1, the last step of Lemma 5.2 (given `[JZ, Theorem 1.1]`), the passage from Propositions 7.1 and 8.1 to Theorem B, and the assembly of Theorem A from four explicit inputs (`[JZ, Theorem 1.1]`, Stallings' theorem `[S]`, the splitting of Sections 3–6, and Propositions 7.1 and 8.1).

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
