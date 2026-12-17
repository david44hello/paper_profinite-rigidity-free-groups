# Lean proofs: steps of the proof of absolute profinite rigidity of free groups

This folder proves in Lean 4, with Lean's mathematical library, the group-theoretic steps of the proof that a finitely generated residually finite group with the same finite quotients as a free group is isomorphic to it, and assembles this theorem from them. Proved without hypotheses beyond the paper's: the reductions of Section 2 (finite rank, ranks zero and one, the case of a generating tuple, torsion-freeness and indicability, isomorphic profinite completions), the formula (1) for subgroups of finite index, the dimension formula (2) for crossed homomorphisms, the vanishing of the second cohomology of the HNN extension with finite coefficients, the Frobenius action of Section 8, the stabilization in Proposition 7.1, and the dimension and rank steps of Section 9. Lemma 5.1 and the last step of Lemma 5.2 are proved for groups that are residually 2 (with the finite quotient data of Section 2). The step of Section 9 from Propositions 7.1 and 8.1 to Theorem B is proved with their joint conclusion as a hypothesis. The theorem itself is proved with four hypotheses: two published results (Jaikin-Zapirain's theorem that such a group is residually p for every prime p; Stallings' theorem on virtually free groups) and two results of the paper that are not formalized (the splitting of Sections 3–6; the detection of Propositions 7.1 and 8.1). Every theorem is proved from Lean's standard axioms and its stated hypotheses.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 19 distinct declarations across 19 mapped rows (12 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
