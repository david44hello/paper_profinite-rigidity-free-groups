# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PRF.eq1_subgroup_quotients` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.eq2_dim` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.eq2_surj` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.lemma_5_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.lemma_5_1_in_G` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.lemma_5_2_step` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.prop71_swindle` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec2_completion_iso` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec2_rank_finite` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec2_s_zero` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec2_small_rank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec2_torsionFree_indicable` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec8_frobenius_action` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec9_H2_vanishing` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec9_H2_zero_HNN` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec9_dim_H1` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec9_finite_detection` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.sec9_rank` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PRF.thmA_of_inputs` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
