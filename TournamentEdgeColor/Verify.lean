module

public import TournamentEdgeColor

/-!
# Axiom Verification Audit for `TournamentEdgeColor`

Prints the Lean 4 kernel axioms used by every public theorem and lemma in
`TournamentEdgeColor` (114/114 declarations covering Top-20 Rank #13 discovery `R19-3-1`:
exact tournament edge-colouring thresholds `t(2, 4) = 8` and `t(3, 3) = 9`, general
lexicographic grid-tournament lower bounds `t(k, l) ≥ k^(l - 1)`, Colour-Reduction ↔
Grid-Embedding equivalence, unconditional exact small cases `t(k, 1) = 1`, `t(1, l) = 1`,
`t(k, 2) = k`, `t(2, 3) = 4`, palette-free CNF equisatisfiability, verified RUP checker
soundness, and `TT_4`/3-cube symmetry-breaking bridges for Girão–Illingworth–Michel–Savery–Scott,
Combinatorica 44 (2024), Conjectures 1.7 & 5.3).

A clean audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any
custom axiom.
-/

-- Faithful definitions, path-vs-walk hierarchy, downward closure, finite-colour reductions,
-- thresholds, Rédei's theorem, Stearns/Erdős-Moser TT_m, and n≥10 cube-base decomposition (Defs.lean: 41 decls)
#print axioms TournamentEdgeColor.Tournament.total
#print axioms TournamentEdgeColor.Tournament.ne_of_edge
#print axioms TournamentEdgeColor.Tournament.not_edge_iff_edge_symm
#print axioms TournamentEdgeColor.hasMonoPath_implies_hasMonoWalk
#print axioms TournamentEdgeColor.hasRainbowPath_implies_hasRainbowWalk
#print axioms TournamentEdgeColor.avoidsWalk_implies_avoidsPath
#print axioms TournamentEdgeColor.hasMonoWalk_iff_adj
#print axioms TournamentEdgeColor.hasMonoPath_iff_adj
#print axioms TournamentEdgeColor.avoidsWalk_iff_of_eq_iff
#print axioms TournamentEdgeColor.avoidsPath_iff_of_eq_iff
#print axioms TournamentEdgeColor.avoidsWalk_pullback
#print axioms TournamentEdgeColor.avoidsPath_pullback
#print axioms TournamentEdgeColor.avoidsWalk_subtournament
#print axioms TournamentEdgeColor.avoidsPath_subtournament
#print axioms TournamentEdgeColor.avoidsWalk_iso
#print axioms TournamentEdgeColor.avoidsPath_iso
#print axioms TournamentEdgeColor.existsAvoidingWalk_implies_existsAvoidingPath
#print axioms TournamentEdgeColor.existsAvoidingWalk_of_le
#print axioms TournamentEdgeColor.existsAvoidingPath_of_le
#print axioms TournamentEdgeColor.triIdx_lt
#print axioms TournamentEdgeColor.triIdx_inj
#print axioms TournamentEdgeColor.exists_fin_edges_recoloring
#print axioms TournamentEdgeColor.avoidsWalk_implies_existsAvoidingWalk
#print axioms TournamentEdgeColor.avoidsPath_implies_existsAvoidingPath
#print axioms TournamentEdgeColor.existsAvoidingWalk_iff_fin_edges
#print axioms TournamentEdgeColor.existsAvoidingPath_iff_fin_edges
#print axioms TournamentEdgeColor.existsAvoidingWalk_iff_fin_sq
#print axioms TournamentEdgeColor.existsAvoidingPath_iff_fin_sq
#print axioms TournamentEdgeColor.isExactWalkThreshold_iff_forall
#print axioms TournamentEdgeColor.isExactPathThreshold_iff_forall
#print axioms TournamentEdgeColor.t_walk_eq_of_isExact
#print axioms TournamentEdgeColor.t_path_eq_of_isExact
#print axioms TournamentEdgeColor.le_t_walk_of_existsAvoidingWalk
#print axioms TournamentEdgeColor.t_walk_le_t_path
#print axioms TournamentEdgeColor.exact_both_of_walk_lower_path_upper
#print axioms TournamentEdgeColor.exists_hamiltonian_path
#print axioms TournamentEdgeColor.exists_transitive_subtournament
#print axioms TournamentEdgeColor.exists_TT3_of_ge_4
#print axioms TournamentEdgeColor.exists_TT4_of_ge_8
#print axioms TournamentEdgeColor.exists_outdeg_ge
#print axioms TournamentEdgeColor.exists_TT4_and_out2_of_ge_10

-- General grid lower bound, Colour-Reduction ↔ Grid-Embedding equivalence,
-- and unconditional exact small thresholds (GridLowerBound.lean: 29 decls)
#print axioms TournamentEdgeColor.gridEmbedding_card_le
#print axioms TournamentEdgeColor.not_hasRainbowWalk_of_fin
#print axioms TournamentEdgeColor.gridEmbedding_avoidsWalk_fin
#print axioms TournamentEdgeColor.gridEmbedding_avoidsWalk
#print axioms TournamentEdgeColor.lexLt_irrefl
#print axioms TournamentEdgeColor.lexLt_asym
#print axioms TournamentEdgeColor.lexLt_trans
#print axioms TournamentEdgeColor.lexLt_complete
#print axioms TournamentEdgeColor.lexGrid_transitive
#print axioms TournamentEdgeColor.lexGrid_isGridTournament
#print axioms TournamentEdgeColor.lexGrid_lower_bound
#print axioms TournamentEdgeColor.lexGrid_lower_bound_path
#print axioms TournamentEdgeColor.lower_bound_2_4
#print axioms TournamentEdgeColor.lower_bound_3_3
#print axioms TournamentEdgeColor.lower_bound_2_3
#print axioms TournamentEdgeColor.lower_bound_k_2
#print axioms TournamentEdgeColor.lower_bound_2_2
#print axioms TournamentEdgeColor.hasGridEmbedding_of_fin_no_monoWalk
#print axioms TournamentEdgeColor.bounded_palette_iff_gridEmbedding
#print axioms TournamentEdgeColor.bounded_palette_card_le
#print axioms TournamentEdgeColor.cr_implies_conj_1_7
#print axioms TournamentEdgeColor.not_existsAvoidingPath_2_k_1
#print axioms TournamentEdgeColor.not_existsAvoidingPath_2_1_l
#print axioms TournamentEdgeColor.exact_k_1
#print axioms TournamentEdgeColor.exact_1_l
#print axioms TournamentEdgeColor.not_existsAvoidingPath_k_2
#print axioms TournamentEdgeColor.exact_k_2
#print axioms TournamentEdgeColor.not_existsAvoidingPath_5_2_3
#print axioms TournamentEdgeColor.exact_2_3

-- Propositional CNF, verified RUP checker, palette-free tournament CNF equisatisfiability,
-- TT_4 & 3-cube symmetry breaking, kernel RUP test, and t(2,4)=8 & t(3,3)=9 bridges (SATCert.lean: 44 decls)
#print axioms TournamentEdgeColor.Lit.negate_negate
#print axioms TournamentEdgeColor.evalLit_negate
#print axioms TournamentEdgeColor.evalLit_mapVar
#print axioms TournamentEdgeColor.satisfies_append_iff
#print axioms TournamentEdgeColor.satisfies_mapCNF_of_comp
#print axioms TournamentEdgeColor.unsat_mapCNF_iff
#print axioms TournamentEdgeColor.classifyClause_ne_conflict
#print axioms TournamentEdgeColor.classifyClause_unit_sound
#print axioms TournamentEdgeColor.rupPassGo_sound
#print axioms TournamentEdgeColor.rupLoop_sound
#print axioms TournamentEdgeColor.isRUP_sound
#print axioms TournamentEdgeColor.checkRUPProof_sound
#print axioms TournamentEdgeColor.pairCode_comm
#print axioms TournamentEdgeColor.pairCode_div_mod
#print axioms TournamentEdgeColor.pairCode_eq_iff
#print axioms TournamentEdgeColor.mem_edgeCodes_iff
#print axioms TournamentEdgeColor.pairCode_mem_edgeCodes
#print axioms TournamentEdgeColor.mem_distinctSeqs_iff
#print axioms TournamentEdgeColor.mem_pathArcNegLits_iff
#print axioms TournamentEdgeColor.length_pathEdges
#print axioms TournamentEdgeColor.getElem_pathEdges
#print axioms TournamentEdgeColor.mem_adjNotSameLits_iff
#print axioms TournamentEdgeColor.mem_pairSameLits_iff
#print axioms TournamentEdgeColor.undirColor_pairCode
#print axioms TournamentEdgeColor.evalLit_arcLit_tourneyEval
#print axioms TournamentEdgeColor.evalLit_notArcLit_tourneyEval
#print axioms TournamentEdgeColor.evalLit_sameLit_tourneyEval
#print axioms TournamentEdgeColor.evalLit_notSameLit_tourneyEval
#print axioms TournamentEdgeColor.avoidingPath_satisfies_cnf
#print axioms TournamentEdgeColor.not_existsAvoidingPath_of_unsat
#print axioms TournamentEdgeColor.existsAvoidingPath_of_sat
#print axioms TournamentEdgeColor.existsAvoidingPath_iff_sat_tourneyPathCNF
#print axioms TournamentEdgeColor.not_existsAvoidingPath_iff_unsat_tourneyPathCNF
#print axioms TournamentEdgeColor.extend_inj_to_equiv
#print axioms TournamentEdgeColor.not_existsAvoidingPath_of_unsat_TT4
#print axioms TournamentEdgeColor.not_existsAvoidingPath_of_unsat_cube33
#print axioms TournamentEdgeColor.rup_check_3_2_2
#print axioms TournamentEdgeColor.exact_2_2_via_rup
#print axioms TournamentEdgeColor.t_2_4_exact_of_unsat
#print axioms TournamentEdgeColor.t_2_4_exact
#print axioms TournamentEdgeColor.t_2_4_exact_of_tt4_rup
#print axioms TournamentEdgeColor.t_3_3_exact_of_unsat
#print axioms TournamentEdgeColor.t_3_3_exact
#print axioms TournamentEdgeColor.t_3_3_exact_of_cube33_rup
