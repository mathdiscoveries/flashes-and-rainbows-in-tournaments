# `TournamentEdgeColor` library

This Lean 4 + Mathlib library holds the proofs behind `Challenge.lean` and `Solution.lean`
one directory up. See `../README.md` for the build commands, the scope of the compared
theorems and the review status.

Parameter convention: the pair `(k, l)` means `k` = forbidden monochromatic directed
walk/path length and `l` = forbidden rainbow directed walk/path length, so Girão et al.'s
`t(ℓ, k) = ℓ^(k - 1)` reads `t(k, l) = k^(l - 1)` here.

## Modules

| Module | Contents |
|---|---|
| `Defs.lean` | Tournaments, directed walks and paths, monochromatic and rainbow avoidance, the thresholds `t_walk` and `t_path`, the path-versus-walk hierarchy, subtournament closure, finite-palette reductions, Rédei's Hamiltonian path theorem and the transitive-subtournament theorem. |
| `GridLowerBound.lean` | Grid embeddings and grid tournaments, the lexicographic grid construction (an avoiding colouring of a tournament on `k^(l - 1)` vertices, for walks and for paths), the colour-reduction ↔ grid-embedding equivalence, the statement that colour reduction implies Conjecture 1.7, and the exact small thresholds `t(k, 1)`, `t(1, l)`, `t(k, 2)` and `t(2, 3)`. |
| `SATCert.lean` | CNF semantics, a verified RUP proof checker, the palette-free CNF encoding `tourneyPathCNF` with both directions of equisatisfiability, and symmetry-breaking bridges. Its certificate-parameterized forms of `t(2, 4) = 8` and `t(3, 3) = 9` are superseded by the unconditional theorems in `MaxLean.lean`. |
| `MaxLeanCore.lean` | Bitmask-encoded tournaments, one-vertex extension decomposition, isomorphism classes and class counting used by the exhaustive kernel checks. |
| `NonIsoCheck.lean` | Weisfeiler–Leman style signatures used to certify that listed class representatives are pairwise non-isomorphic. |
| `Class23.lean`, `Class24.lean`, `Class33.lean` | The walk-good ↔ grid-embeddable classifications and colour reduction for `(2, 3)`, `(2, 4)` and `(3, 3)`. |
| `Ext24_*.lean`, `Ext33_*.lean`, `Bad24_*.lean`, `Bad33P_*.lean`, `Bad33W.lean`, `Obs24.lean`, `Obs33.lean` | Enumeration data and certificates for the exhaustive kernel searches. |
| `MaxLean.lean` | The unconditional theorems `thm_t_2_4_unconditional`, `thm_t_3_3_unconditional`, the extremal characterizations, `colorReduction_23_24_33` and `prop_grid_classification_unconditional`. |
| `Witnesses.lean` | Closed instantiations of the universally quantified theorems. |

## Audit modules

- `Verify.lean` runs `#print axioms` on the public theorems of the library; `axioms.out`
  holds its output.
- `VerifyDraft2.lean` and `VerifyMaxLean.lean` are the axiom audits for the companion paper
  draft and the unconditional module; `axioms-draft2.out` and `axioms-maxlean.out` hold their
  output.
- `Sanity.lean` checks the definitions on small cases and gives hypothesis-satisfiability witnesses.
