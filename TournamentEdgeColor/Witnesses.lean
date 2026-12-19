/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.GridLowerBound
public import TournamentEdgeColor.SATCert

/-!
# Closed Instantiation Witnesses for `TournamentEdgeColor`

Closed concrete instantiations of the four universally quantified theorems in
`TournamentEdgeColor`, verifying non-vacuity inside the Lean 4 kernel without
modifying any proof module.
-/

@[expose] public section

namespace TournamentEdgeColor.Witnesses

/-- Closed instantiation of `TournamentEdgeColor.lexGrid_lower_bound` at `(k, l) = (2, 4)`. -/
theorem lexGrid_lower_bound_nonvacuous :
    ExistsAvoidingWalk (2 ^ (4 - 1)) 2 4 :=
  TournamentEdgeColor.lexGrid_lower_bound (k := 2) (l := 4) (by decide) (by decide)

/-- Closed instantiation of `TournamentEdgeColor.bounded_palette_iff_gridEmbedding` at `(n, k, d) = (4, 2, 2)`. -/
theorem bounded_palette_iff_gridEmbedding_nonvacuous :
    (∃ c : Fin (2 ^ 2) → Fin (2 ^ 2) → Fin 2, AvoidsWalk 2 (2 + 1) (lexGrid 2 2) c) ↔
      HasGridEmbedding (lexGrid 2 2) 2 2 :=
  TournamentEdgeColor.bounded_palette_iff_gridEmbedding (n := 2 ^ 2) (k := 2) (d := 2)
    (by decide) (by decide) (lexGrid 2 2)

/-- Closed instantiation of `TournamentEdgeColor.exact_k_2` at `k = 2`. -/
theorem exact_k_2_nonvacuous :
    IsExactWalkThreshold 2 2 2 ∧ IsExactPathThreshold 2 2 2 ∧
      t_walk 2 2 = 2 ∧ t_path 2 2 = 2 :=
  TournamentEdgeColor.exact_k_2 (k := 2) (by decide)

/-- Closed instantiation of `TournamentEdgeColor.existsAvoidingPath_iff_sat_tourneyPathCNF` at `(n, k, l) = (2, 2, 2)`. -/
theorem existsAvoidingPath_iff_sat_tourneyPathCNF_nonvacuous :
    ExistsAvoidingPath 2 2 2 ↔
      ∃ σ : Eval TourneyVar, Satisfies σ (tourneyPathCNF 2 2 2) :=
  TournamentEdgeColor.existsAvoidingPath_iff_sat_tourneyPathCNF (n := 2) (k := 2) (l := 2)
    (by decide)

/-- Negative definition test: no 3-vertex tournament admits a `(2, 2)`-walk-avoiding edge colouring. -/
theorem not_existsAvoidingWalk_3_2_2 :
    ¬ ExistsAvoidingWalk 3 2 2 :=
  (TournamentEdgeColor.exact_k_2 (k := 2) (by decide)).1.2

end TournamentEdgeColor.Witnesses
