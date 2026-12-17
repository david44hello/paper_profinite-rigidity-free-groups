# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the group-theoretic steps of the proof of Theorem A (Remeslennikov's conjecture for free groups) that do not need the geometry of the paper, and assembles Theorem A from them. Every theorem is proved from Lean's standard axioms and its stated hypotheses. Theorem A (`thmA_of_inputs`) has four hypotheses beyond those of the paper: two published results ([JZ, Theorem 1.1] and Stallings' theorem) and two results of the paper that are not formalized (the geometric output of Part 1, Sections 3–6; and the joint conclusion of Propositions 7.1 and 8.1, which rest on hyperbolic geometry and the Lang–Weil estimates).

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [PRF/Defs.lean](PRF/Defs.lean) and the statements in [PRF/Paper/Statements.lean](PRF/Paper/Statements.lean).

## The setting in Lean

- `SameFiniteQuotients G H`: a finite group is a quotient of `G` exactly when it is a quotient of `H` (tested on finite groups in `Type`, which loses nothing up to isomorphism).
- `ResiduallyP p G`: every nontrivial element of `G` has nontrivial image in some finite `p`-group quotient.
- `IsFreeFactor A`: for some subgroup `C`, the natural map from the free product `A ∗ C` to `V` is bijective.
- HNN extensions are Mathlib's `HNNExtension V A B φ`, with stable letter `t` and `t a t⁻¹ = φ a`. `bassSerreGraph φ` is the Bass–Serre tree: its vertices are the cosets `g V`, and the edge `g A` joins `g V` and `g t⁻¹ V`. `Acylindrical φ` says that for some `L`, any two vertices at distance at least `L` have stabilizers `g V g⁻¹` and `h V h⁻¹` with trivial intersection; in a tree this is the pointwise stabilizer of the segment between them.
- `crossedHoms ρ` are the crossed homomorphisms `c (g h) = c g + ρ g (c h)` and `principalCrossedHoms ρ` those of the form `g ↦ ρ g m − m`, for a representation `ρ` with left action.
- Group cohomology is Mathlib's `groupCohomology` of a representation (`Rep`). The left module structure on `H²(W, kW)` used in Sections 7–9 is the map induced by right multiplication by `w⁻¹` on `kW` (`Rep.leftRegularHom`).

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [PRF/Paper/Statements.lean](PRF/Paper/Statements.lean) are the exact claims.

Section 2:

- `sec2_rank_finite`: if a finitely generated group has the same finite quotients as a free group `F`, the rank of `F` is finite.
- `sec2_completion_iso`: finitely generated groups with the same finite quotients have isomorphic profinite completions.
- `sec2_small_rank`: Theorem A when the rank is `0` or `1`.
- `sec2_s_zero`: if `r` elements generate `G` and `G` has the same finite quotients as the free group `F_r`, the induced map `F_r → G` is bijective. Along the way the file proves that free groups are residually finite.
- `sec2_torsionFree_indicable`: a group that is residually `p` for every prime `p` is torsion-free, and each of its nontrivial finitely generated subgroups maps onto `ℤ`.
- `eq1_subgroup_quotients`, (1): if `G` is finitely generated with the same finite quotients as `F_r` (`r ≥ 2`), every subgroup `U` of finite index has the same finite quotients as the free group of rank `1 + [G : U](r − 1)`.
- `eq2_dim`, (2): if `U` is finitely generated with the same finite quotients as `F_a`, then `dim Z¹(U, M) = a · dim M` for every finite-dimensional representation `M` over a finite field.
- `eq2_surj`: under the same hypotheses, a surjection of representations induces a surjection on crossed homomorphisms.

Section 5:

- `lemma_5_1`: Lemma 5.1 for a finitely generated group `H` that is residually `2` and whose subgroups of finite index have the same finite quotients as free groups of finite rank.
- `lemma_5_1_in_G`: Lemma 5.1 for a subgroup `H` of finite index in `G`, where `G` is finitely generated with the same finite quotients as `F_r` (`r ≥ 2`) and residually `2`.
- `lemma_5_2_step`: the last step of Lemma 5.2, in the same setting as `lemma_5_1_in_G`: a finite nonempty family of nontrivial finitely generated subgroups of `ker χ` is not mapped into itself, up to conjugacy in `ker χ`, by conjugation with an element on which `χ` is nonzero.

Sections 7 and 8:

- `prop71_swindle`: the last paragraph of the proof of Proposition 7.1: if `P` is countably generated and projective, then `P ⊕ R^(ℕ)` has a basis indexed by `ℕ`.
- `sec8_frobenius_action`: the coordinatewise power `x ↦ x^(p^e)` on `Kⁿ` is an invertible `𝔽_p`-linear operator `T`, and if `ρ(φ a)` is `ρ(a)` with every entry raised to the power `p^e`, then `t ↦ T` and `v ↦ ρ(v)` define an action of the HNN extension.

Section 9:

- `sec9_dim_H1`: `dim Z¹ − dim B¹ = (a − 1) dim M + dim M^U` under the hypotheses of `eq2_dim`.
- `sec9_H2_vanishing`: for a cochain complex `C⁰ → C¹ → C²` of finite-dimensional spaces with Euler characteristic `(1 − a) m` and `dim H¹ = (a − 1) m + dim H⁰`, the top cohomology vanishes.
- `sec9_H2_zero_HNN`: if the HNN extension `W` of `F_n` has the same finite quotients as `F_a`, its edge group is generated by `b` elements and `a + b = n + 1`, then `H²(W, M) = 0` for every finite-dimensional representation `M` over a finite prime field.
- `sec9_finite_detection`: the proof of Theorem B in Section 9, for an HNN extension `W` of `F_n` whose first edge image is a free factor and a finite prime field `k`: if `H²(W, kW)` has a `kW`-module map to a finite-dimensional module that does not vanish on some element, then `H²(W, M) ≠ 0` for some finite-dimensional `M` over `k`.
- `sec9_rank`: a group isomorphic to a free group and with the same finite quotients as the free group of finite rank `r` is isomorphic to it.
- `thmA_of_inputs`: Theorem A, from the four hypotheses listed below (`hJZ`, `hS`, `hPart1`, `hP78`).

## Taken as given

No theorem uses an axiom beyond Lean's standard three; the proved implications use those axioms and their stated hypotheses. The following inputs appear as explicit hypotheses of the theorems that use them:

- `hJZ`: A. Jaikin-Zapirain, *The finite and solvable genus of finitely generated free and surface groups*, Research in the Mathematical Sciences 10 (2023), Theorem 1.1, at the instances used: `G` is residually `p` for every prime `p` (`thmA_of_inputs`), and residually `2` (`lemma_5_1_in_G`, `lemma_5_2_step`; `lemma_5_1` assumes it for `H`).
- `hS`: J. R. Stallings, *On torsion-free groups with infinitely many ends*, Annals of Mathematics 88 (1968), at the instance used in Section 9: a finitely generated torsion-free group with a free subgroup of finite index is free (also stated as 5.B.3 in J. R. Stallings, *Group Theory and Three-Dimensional Manifolds*, Yale University Press, 1971, p. 58).
- `hPart1`: the geometric output of Part 1 of the paper (Sections 3–6), for rank `r ≥ 2`: a subgroup `W` of finite index in `G` which is an acylindrical HNN extension of the free group of rank `n` over free factors, with edge group generated by `b` elements, and the Euler characteristic (7) in the form `a(W) + b = n + 1`.
- `hP78`: the joint conclusion of Propositions 7.1 and 8.1 for every nonfree acylindrical HNN extension of a free group of finite rank over free factors: a `kW`-module map from `H²(W, kW)` to a finite-dimensional module that does not vanish on some element.
- In `lemma_5_1`, the formula (1) for the subgroups of finite index of `H` appears as a hypothesis; `lemma_5_1_in_G` derives it from `eq1_subgroup_quotients`.

## Not formalized

Theorem B as a whole and the unconditional Theorem A; Lemmas 3.1, 4.1, 5.2 (apart from its last step), 6.1 and 7.2; Propositions 7.1 and 8.1; the HNN splitting of Section 5 with its classifying complex and (7); the hyperbolicity of `W` (Section 6); the tree facts of Section 5; and the characteristic-zero form of (2). These rest on Novikov rings and the Linnell division ring ([F], [J21], [JZ, Section 4.2]), Bass–Serre theory, hyperbolic groups and their boundaries ([M], [M14], [M15], [MM], [MS]), Stallings' theorem on ends [S] and the Lang–Weil estimates [SV].

## Where Lean takes another route

- (1), (2) and the surjectivity of crossed homomorphisms are proved by counting homomorphisms to finite groups and comparing their images, not through the profinite completion. For (1) the count uses crossed homomorphisms into wreath products and inversion over the lattice of subgroups, instead of the covering graph of the rose.
- `sec2_s_zero` proves that free groups are residually finite (by finite permutation representations) and compares finite images, instead of Hopficity of profinite completions.
- Lemma 5.1 uses characters with values in `ℤ/2`: some positive power of the normalizing element fixes all of them, and a crossed lift to a cyclic module of twice the height gives the contradiction. The paper uses cyclic modules of growing `p`-power order.
- The vanishing of `H²(W, M)` is proved for Mathlib's group cohomology of `W` from the HNN presentation (`n + 1` generators and `b` relations), the finite quotient data and `a + b = n + 1`. The paper uses the classifying complex of Section 5 and its Euler characteristic.
- The proof of Theorem B from Propositions 7.1 and 8.1 does not pass through the identification `H²(W, M) = D ⊗ M`: it uses the finite permutation module on the cosets of the kernel of the detecting action, where the paper uses the dual module.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `PRF/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 19 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats seven of them.
- The Lean kernel replayed the 16 modules containing declarations. The root module contains imports only.
- The export of the whole library (456 constants of the library, 37,047 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. The last two are runs of the same implementation. All seven runs passed. Neither the replay nor the export covers `unsafe` or `partial` compiler helpers; no theorem depends on them.
- `lake comparator` on the 19 theorems, standard and `--paranoid`, with NanoDa 0.4.32; the `--paranoid` run also used the bundled NanoDa and the further kernels above. Both runs ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
