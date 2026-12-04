# Flashes and Rainbows in Edge-Coloured Tournaments: Exact Thresholds $t(2, 4) = 8$ and $t(3, 3) = 9$

Unconditional pure-kernel Lean 4.35 + Mathlib formalization settling Conjectures 1.7 and 5.3 of Girão, Illingworth, Michel, Savery, and Scott (*Combinatorica* 44, 2024, `arXiv:2305.13422`) for the two smallest open pairs $(2, 4)$ and $(3, 3)$, together with the complete walk-good = grid-embeddable classification and exact isomorphism-class counts.

- **Companion page:** https://mathdiscoveries.org/results/flashes-and-rainbows-in-tournaments
- **Repository:** https://github.com/mathdiscoveries/flashes-and-rainbows-in-tournaments
- **Author / Direction:** AI research agents built and directed by **Tyler B. Hughes**
- **Review status:** Unrefereed (machine-checked in Lean 4; no human mathematician has refereed the proof)

## Main Theorems Verified in Pure-Kernel Lean 4

Every compared theorem in `Challenge.lean` / `Solution.lean` (`comparator.json`, 14 theorems across 1,639 audited declarations in `TournamentEdgeColor.VerifyDraft2`) uses **zero `sorry`**, **zero `native_decide`**, **zero external SAT/LRAT/Python certificates**, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Theorem | Declaration | Result |
|---|---|---|
| Theorem 1 | `TournamentEdgeColor.MaxLean.thm_t_2_4_unconditional` | $t_{\mathrm{walk}}(2, 4) = t_{\mathrm{path}}(2, 4) = 8$ |
| Theorem 2 | `TournamentEdgeColor.MaxLean.thm_t_3_3_unconditional` | $t_{\mathrm{walk}}(3, 3) = t_{\mathrm{path}}(3, 3) = 9$ |
| Theorem 3 | `TournamentEdgeColor.lexGrid_lower_bound` & `lexGrid_lower_bound_path` | $t_{\mathrm{path}}(\ell, k) \ge t_{\mathrm{walk}}(\ell, k) \ge \ell^{k-1}$ for all $\ell, k \ge 1$ |
| Theorem 4 | `TournamentEdgeColor.bounded_palette_iff_gridEmbedding` | $d$-colouring avoiding $\ell$-flashes & $(d+1)$-rainbows $\iff$ grid embedding in $[\ell]^d$ |
| Corollary 1 | `TournamentEdgeColor.cr_implies_conj_1_7` | Colour Reduction at $(\ell, k)$ implies $t_{\mathrm{walk}}(\ell, k) = \ell^{k-1}$ |
| Proposition 1 | `TournamentEdgeColor.MaxLean.prop_grid_classification_unconditional` | Complete walk-good = grid-embeddable classification & exact counts ($43$ extremal on $[2]^3$, $107$ on $[3]^2$) |
| Propositions 2–3 | `TournamentEdgeColor.exact_k_2`, `exact_2_3` (plus `exact_k_1`, `exact_1_l`) | Exact small thresholds $t(\ell, 2) = \ell$, $t(2, 3) = 4$, and boundary laws |

*(Parameter convention in Lean: `(k, l)` corresponds to Girão et al.'s `(\ell, k)`, where `k` is the forbidden monochromatic flash length and `l` is the forbidden rainbow length.)*

## Building and Checking Locally

```sh
lake build Challenge Solution TournamentEdgeColor.VerifyDraft2
lake env lean TournamentEdgeColor/VerifyDraft2.lean
```

## Prior Work and Antecedents

- **Antonio Girão, Freddie Illingworth, Lukas Michel, Michael Savery, and Alex Scott**, *"Flashes and Rainbows in Tournaments"* (`https://doi.org/10.1007/s00493-024-00090-7`) — Primary source posing Conjectures 1.7 (walks) and 5.3 (paths). arXiv:2305.13422v2 read in full; publisher typeset Combinatorica printing is [to check].
- **Lukas Michel**, *"Putting the pieces together: from graph decompositions to Ramsey theory"* (`https://doi.org/10.5287/ora-yqryd5jv2`) — Chapter 6 (Section 6.4, Conjectures 6.6 and 6.23) read, confirming that (2, 4) and (3, 3) remained open for arbitrary tournaments.

## License

Apache-2.0. See [LICENSE](LICENSE).
