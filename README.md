# Flashes and Rainbows in Edge-Coloured Tournaments: Exact Thresholds $t(2, 4) = 8$ and $t(3, 3) = 9$

Unconditional pure-kernel Lean 4.35 + Mathlib formalization settling Conjectures 1.7 and 5.3 of Girão, Illingworth, Michel, Savery, and Scott (*Combinatorica* 44, 2024, `arXiv:2305.13422`) for the two smallest open pairs $(2, 4)$ and $(3, 3)$, together with the complete walk-good = grid-embeddable classification and exact isomorphism-class counts.

- **Companion page:** https://mathdiscoveries.org/results/flashes-and-rainbows-in-tournaments
- **Repository:** https://github.com/mathdiscoveries/flashes-and-rainbows-in-tournaments
- **Author / Maintainer:** Tyler B. Hughes
- **Provenance:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Main Theorems Verified in Pure-Kernel Lean 4

The 14 compared theorems (`comparator.json`) are proved in `Solution.lean` and the `TournamentEdgeColor` library with **zero `sorry`**, **zero `native_decide`**, **zero external SAT or proof-log certificates** (no external proof-log artifact is used or pinned in this repository), and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), as checked by `#print axioms` on the 1,644 declarations explicitly listed in `TournamentEdgeColor/VerifyDraft2.lean`. `Challenge.lean` states the same 14 theorems with `sorry` placeholders by design; after submission, Palomar's Comparator checks `Solution.lean` against `Challenge.lean`.

| Theorem | Declaration | Result |
|---|---|---|
| Theorem 1 | `TournamentEdgeColor.MaxLean.thm_t_2_4_unconditional` | $t_{\mathrm{walk}}(2, 4) = t_{\mathrm{path}}(2, 4) = 8$ |
| Theorem 2 | `TournamentEdgeColor.MaxLean.thm_t_3_3_unconditional` | $t_{\mathrm{walk}}(3, 3) = t_{\mathrm{path}}(3, 3) = 9$ |
| Theorem 3 | `TournamentEdgeColor.lexGrid_lower_bound` & `lexGrid_lower_bound_path` | For all $\ell, k \ge 1$, an edge-coloured tournament on $\ell^{k-1}$ vertices avoids both $\ell$-flashes and $k$-rainbows, for walks and for paths (the order lower bound behind $t(\ell, k) \ge \ell^{k-1}$; the inequality for the supremum-defined thresholds also needs boundedness of the admissible orders, which is formalized only in the exact cases) |
| Theorem 4 | `TournamentEdgeColor.bounded_palette_iff_gridEmbedding` | $d$-colouring avoiding $\ell$-flashes & $(d+1)$-rainbows $\iff$ grid embedding in $[\ell]^d$ |
| Corollary 5 | `TournamentEdgeColor.cr_implies_conj_1_7` | Colour Reduction at $(\ell, k)$ implies $t_{\mathrm{walk}}(\ell, k) = \ell^{k-1}$ |
| Proposition 6 | `TournamentEdgeColor.MaxLean.prop_grid_classification_unconditional` | Complete walk-good = grid-embeddable classification & exact counts ($43$ extremal on $[2]^3$, $107$ on $[3]^2$) |
| Propositions 8–9 | `TournamentEdgeColor.exact_k_2`, `exact_2_3` (plus `exact_k_1`, `exact_1_l`) | Exact small thresholds $t(\ell, 2) = \ell$, $t(2, 3) = 4$, and boundary laws |

*(Parameter convention in Lean: `(k, l)` corresponds to Girão et al.'s `(\ell, k)`, where `k` is the forbidden monochromatic flash length and `l` is the forbidden rainbow length.)*

## Building and Checking Locally

```sh
lake build Challenge Solution TournamentEdgeColor.VerifyDraft2
lake env lean TournamentEdgeColor/VerifyDraft2.lean
```

## Prior Work and Antecedents

- **Antonio Girão, Freddie Illingworth, Lukas Michel, Michael Savery, and Alex Scott**, *"Flashes and Rainbows in Tournaments"* (`https://doi.org/10.1007/s00493-024-00090-7`) — Primary source posing Conjectures 1.7 (walks) and 5.3 (paths). arXiv:2305.13422v2 read in full (all locators refer to arXiv:2305.13422v2; publisher typeset Combinatorica printing not compared).
- **Lukas Michel**, *"Putting the pieces together: from graph decompositions to Ramsey theory"* (`https://doi.org/10.5287/ora-yqryd5jv2`) — Chapter 6 (Section 6.4, Conjectures 6.6 and 6.23) read, confirming that (2, 4) and (3, 3) remained open for arbitrary tournaments.
- **J. Fox, B. Sudakov and Y. Wigderson**, *"Color-avoiding directed paths in tournaments"* (`https://arxiv.org/abs/2512.10438`, 2025) — a neighbouring result: long colour-avoiding directed paths in edge-coloured tournaments, with no rainbow condition.
- **W. Li, S. Zhang, Y. Bai and R. Li**, *"Rainbow triangles in arc-colored tournaments"* (`https://doi.org/10.1007/s00373-021-02313-w`, Graphs and Combinatorics, 2021) — a neighbouring result: rainbow triangles in arc-coloured tournaments.
- **H. Galeana-Sánchez and R. Rojas-Monroy**, *"Monochromatic paths and at most 2-coloured arc sets in edge-coloured tournaments"* (`https://doi.org/10.1007/s00373-005-0618-z`, Graphs and Combinatorics, 2005) — a neighbouring result: kernels by monochromatic paths in edge-coloured tournaments.
- **Hanno Lefmann, Vojtěch Rödl, and Robin Thomas**, *"Monochromatic vs multicolored paths"* (`https://doi.org/10.1007/BF02351589`, Graphs and Combinatorics 8, 1992, 323–332) — Transitive-tournament threshold $f(\ell, k)$ extended by Girão et al. (bibliographic metadata verified; results cited via Girão et al. 2024; full text not read).
- **László Rédei**, *"Ein kombinatorischer Satz"* (`https://zbmath.org/0009.14606`, Acta Litt. Sci. Szeged 7, 1934, 39–43) — Classical Hamiltonian directed path theorem for finite tournaments, re-proved independently in `Defs.lean` (bibliographic metadata verified via zbMATH; historical print not read).
- **Richard Stearns**, *"The Voting Problem"* (`https://doi.org/10.1080/00029890.1959.11989405`, Amer. Math. Monthly 66, 1959, 761–763) — Classical $TT_m$ subtournament bound $n \ge 2^{m-1}$, re-proved independently in `Defs.lean` (bibliographic metadata verified; full text not read).
- **Nathan Wetzler, Marijn J. H. Heule, and Warren A. Hunt Jr.**, *"DRAT-trim: Efficient Checking and Trimming Using Expressive Clausal Proofs"* (`https://doi.org/10.1007/978-3-319-09284-3_31`, LNCS 8561, 2014, 422–429) — Historical external SAT proof checker referenced only for context; no theorem here depends on it (bibliographic metadata verified; full text not read).
- **Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann, and Peter Schneider-Kamp**, *"Efficient Certified RAT Verification"* (`https://doi.org/10.1007/978-3-319-63046-5_14`, LNCS 10395, 2017, 220–236) — Historical certified RAT proof checker referenced only for context; no theorem here depends on it and no external proof-log artifact is pinned in this repository (bibliographic metadata verified; full text not read).
- **Yong Kiam Tan, Marijn J. H. Heule, and Magnus O. Myreen**, *"`cake_lpr`: Verified Propagation Redundancy Checking in CakeML"* (`https://doi.org/10.1007/978-3-030-72013-1_12`, LNCS 12652, 2021, 223–241) — Historical verified LPR checker referenced only for context; no theorem here depends on it (bibliographic metadata verified; full text not read).
- Xihe Li, Xiangxiang Liu, "Constrained Ramsey numbers for rainbow $P_5$" ([arXiv:2510.18243](https://arxiv.org/abs/2510.18243)).
- Daniel Brosch, Bernard Lidický, Sydney Miyasaki, Diane Puges, "Lower and Upper Bounds for Small Canonical and Ordered Ramsey Numbers" ([arXiv:2511.04364](https://arxiv.org/abs/2511.04364)).
- Tao Jiang, Dhruv Mubayi, "NOTE New Upper Bounds for a Canonical Ramsey Problem" ([doi:10.1007/s004930070037](https://doi.org/10.1007/s004930070037)).

## License

Apache-2.0. See [LICENSE](LICENSE).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
