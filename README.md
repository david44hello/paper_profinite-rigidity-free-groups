# Remeslennikov's (1976) Conjecture Proved; Finite Quotients Uniquely Identify Free Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/CXPFT.OJRAF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25566998  
**Zenodo Concept DOI:** [10.5281/zenodo.25317712](https://doi.org/10.5281/zenodo.25317712)  
**Hexagon:** [hexagon:2612.03296](https://hexagonmath.org/2612.03296)

This repository contains the frozen manuscript ([`paper/profinite_rigidity_free_groups_v3.pdf`](paper/profinite_rigidity_free_groups_v3.pdf), `v3`), public LaTeX source ([`paper/profinite_rigidity_free_groups_v3.tex`](paper/profinite_rigidity_free_groups_v3.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Remeslennikov's (1976) Conjecture Proved; Finite Quotients Uniquely Identify Free Groups*.

## Summary

We prove Remeslennikov's conjecture for free groups: if a finitely generated residually finite group and a free group have the same finite quotients, then they are isomorphic. No finite presentation, subgroup separability, or geometric hypothesis on the competing group is required. Passing to a finite-index subgroup, we build an acylindrical HNN extension of a finite-rank free group in which both edge maps identify free factors. To rule out nonfree splittings, we use boundary geometry of hyperbolic one-ended factors to control compactly supported cohomology over an edge group. We then form a correspondence between marked representation varieties and apply Hrushovski's twisted Lang–Weil theorem to detect any nonzero group-ring cohomology class in a finite-dimensional module over a finite field.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/profinite_rigidity_free_groups_v3.pdf` | Frozen `v3` manuscript PDF (21 pages) |
| `paper/profinite_rigidity_free_groups_v3.tex` | Public LaTeX source for `v3` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`PRF`, `14` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `19` mapped declarations, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_profinite-rigidity-free-groups/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 14 of 19 checked statements are proved unconditionally (the finite-rank, profinite-completion, small-rank, residual-p torsion-freeness and local indicability, equation 1, equation 2 over finite fields, and cocycle-surjectivity steps of Section 2, the s equals zero step of Section 3, the Eilenberg swindle closing Proposition 7.1, the Frobenius-point HNN action of Section 8, and the cohomology-dimension, Euler-characteristic, HNN second-cohomology vanishing, and abelianization-rank steps of Section 9), and 5 (Lemma 5.1, its version for finite-index subgroups of G, the final permutation step of Lemma 5.2, the final deduction of Theorem B in Section 9, and the assembly of Theorem A) are proved from Theorem 1.1 of Jaikin-Zapirain (2023), Stallings' theorem (Stallings, 1968), equation 1 when Lemma 5.1 is stated abstractly for H, the finite-index acylindrical free-factor HNN splitting and Euler-characteristic identity of Sections 3–6, and the joint finite-dimensional detection conclusion of Propositions 7.1 and 8.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Characteristic-zero equation 2, Lemmas 3.1, 4.1, 5.2, 6.1, and 7.2, the Bass–Serre tree arguments of Section 5, the hyperbolicity step of Section 6, Propositions 7.1 and 8.1, and Theorem B as standalone results are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:17:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
