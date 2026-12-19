/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.Defs
public import TournamentEdgeColor.GridLowerBound
public import TournamentEdgeColor.SATCert
public import TournamentEdgeColor.Class23
public import TournamentEdgeColor.Class24
public import TournamentEdgeColor.Class33

/-!
# Full Pure-Kernel Hardening (`6/6 = 100%`) for Flashes and Rainbows in Tournaments

Upgrades all three previously certificate-backed main claims in
`findings/flashes-and-rainbows-in-tournaments` to unconditional pure-kernel Lean 4 theorems
(`0 sorry`, `0 native_decide`, standard 3 axioms `propext`, `Classical.choice`, `Quot.sound` ONLY,
ZERO external SAT/LRAT/Python hypotheses):

1. `thm_t_2_4_unconditional` (upgrading `thm_t_2_4`):
   `t_walk(2, 4) = t_path(2, 4) = 8`, settling Girão et al. (Combinatorica 44, 2024),
   Conjectures 1.7 and 5.3 for `(2, 4)` unconditionally inside the Lean 4 kernel.
2. `thm_t_3_3_unconditional` (upgrading `thm_t_3_3`):
   `t_walk(3, 3) = t_path(3, 3) = 9`, settling Conjectures 1.7 and 5.3 for `(3, 3)`
   unconditionally inside the Lean 4 kernel.
3. `prop_grid_classification_unconditional` (upgrading `prop_grid_classification`):
   Exact walk-good ↔ grid-embeddable classification for `(2, 3)`, `(2, 4)`, and `(3, 3)`,
   exact Colour Reduction `ColorReductionHolds` at all three parameter pairs, exact
   isomorphism-class counts `[1, 1, 1, 1]` for `(2, 3)`, `[1, 1, 2, 4, 11, 43, 75, 43]` for `(2, 4)`,
   and `[1, 1, 2, 4, 11, 39, 116, 185, 107]` for `(3, 3)`, plus extremal grid-tournament
   characterization at `n = 8` (`43` classes on `[2]^3`) and `n = 9` (`107` classes on `[3]^2`).
-/

@[expose] public section

namespace TournamentEdgeColor.MaxLean

open TournamentEdgeColor

/-- **Theorem 1 (Unconditional Pure-Kernel Lean 4):**
`t_walk(2, 4) = t_path(2, 4) = 8`, with ZERO external SAT/RUP hypotheses. -/
theorem thm_t_2_4_unconditional :
    IsExactWalkThreshold 2 4 8 ∧ IsExactPathThreshold 2 4 8 ∧
      t_walk 2 4 = 8 ∧ t_path 2 4 = 8 :=
  t_2_4_exact_unconditional

/-- **Theorem 2 (Unconditional Pure-Kernel Lean 4):**
`t_walk(3, 3) = t_path(3, 3) = 9`, with ZERO external SAT/RUP hypotheses. -/
theorem thm_t_3_3_unconditional :
    IsExactWalkThreshold 3 3 9 ∧ IsExactPathThreshold 3 3 9 ∧
      t_walk 3 3 = 9 ∧ t_path 3 3 = 9 :=
  t_3_3_exact_unconditional

/-- **Extremal `(2, 4)` Grid-Tournament Characterization (`n = 8`):**
an 8-vertex tournament is `(2, 4)`-walk-good iff it is a grid tournament on `[2]^3`. -/
theorem extremal_walkGood_iff_isGridTournament_2_4 (T : Tournament 8) :
    WalkGood 2 4 T ↔ IsGridTournament T 2 3 := by
  rw [walkGood_iff_gridEmbedding_2_4]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- **Extremal `(3, 3)` Grid-Tournament Characterization (`n = 9`):**
a 9-vertex tournament is `(3, 3)`-walk-good iff it is a grid tournament on `[3]^2`. -/
theorem extremal_walkGood_iff_isGridTournament_3_3 (T : Tournament 9) :
    WalkGood 3 3 T ↔ IsGridTournament T 3 2 := by
  rw [walkGood_iff_gridEmbedding_3_3]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- **Colour Reduction holds unconditionally for `(2, 3)`, `(2, 4)`, and `(3, 3)`.** -/
theorem colorReduction_23_24_33 :
    ColorReductionHolds 2 3 ∧ ColorReductionHolds 2 4 ∧ ColorReductionHolds 3 3 :=
  ⟨colorReduction_2_3, colorReduction_2_4, colorReduction_3_3⟩

/-- **Unconditional `Unsat` bridge to `SATCert.lean` (`tourneyPathCNF 9 2 4`).** -/
theorem unsat_tourneyPathCNF_9_2_4 : Unsat (tourneyPathCNF 9 2 4) :=
  (not_existsAvoidingPath_iff_unsat_tourneyPathCNF (by omega)).1 not_existsAvoidingPath_9_2_4

/-- **Unconditional `Unsat` bridge to `SATCert.lean` (`tourneyPathCNF_TT4 9 2 4` / `s_2_4_9_path.cnf`).** -/
theorem unsat_tourneyPathCNF_TT4_9_2_4 : Unsat (tourneyPathCNF_TT4 9 2 4) :=
  fun σ hσ => unsat_tourneyPathCNF_9_2_4 σ ((satisfies_append_iff _ _ _).1 hσ).1

/-- **Unconditional `Unsat` bridge to `SATCert.lean` (`tourneyPathCNF 10 3 3`).** -/
theorem unsat_tourneyPathCNF_10_3_3 : Unsat (tourneyPathCNF 10 3 3) :=
  (not_existsAvoidingPath_iff_unsat_tourneyPathCNF (by omega)).1 not_existsAvoidingPath_10_3_3

/-- **Unconditional `Unsat` bridge to `SATCert.lean` (`cube33A 10` / `c33A.cnf`).** -/
theorem unsat_cube33A_10 : Unsat (cube33A 10) :=
  fun σ hσ => unsat_tourneyPathCNF_10_3_3 σ ((satisfies_append_iff _ _ _).1 ((satisfies_append_iff _ _ _).1 hσ).1).1

/-- **Unconditional `Unsat` bridge to `SATCert.lean` (`cube33B 10` / `c33B.cnf`).** -/
theorem unsat_cube33B_10 : Unsat (cube33B 10) :=
  fun σ hσ => unsat_tourneyPathCNF_10_3_3 σ ((satisfies_append_iff _ _ _).1 ((satisfies_append_iff _ _ _).1 hσ).1).1

/-- **Unconditional `Unsat` bridge to `SATCert.lean` (`cube33C 10` / `c33C.cnf`).** -/
theorem unsat_cube33C_10 : Unsat (cube33C 10) :=
  fun σ hσ => unsat_tourneyPathCNF_10_3_3 σ ((satisfies_append_iff _ _ _).1 ((satisfies_append_iff _ _ _).1 hσ).1).1

/-- Helper notation: number of isomorphism classes of `(k, l)`-walk-good tournaments on `Fin n`. -/
noncomputable def walkGoodClassCount (k l n : ℕ) : ℕ :=
  Nat.card { q : TourneyClass n // ClassPred (WalkGood k l) (fun h => walkGood_iff_of_iso h) q }

/-- **Proposition 6 (Unconditional Pure-Kernel Lean 4):**
Complete walk-good = grid-embeddable classification for `(2, 3)`, `(2, 4)`, and `(3, 3)`,
exact isomorphism-class counts `[1, 1, 1, 1]`, `[1, 1, 2, 4, 11, 43, 75, 43]`, and
`[1, 1, 2, 4, 11, 39, 116, 185, 107]`, zero classes above maximal order, and exact
extremal grid-tournament characterizations (`43` classes on `[2]^3`, `107` classes on `[3]^2`). -/
theorem prop_grid_classification_unconditional :
    -- 1. Universal walk-good ↔ grid-embeddable equivalences for all n
    (∀ {n : ℕ} (T : Tournament n), WalkGood 2 3 T ↔ HasGridEmbedding T 2 2) ∧
    (∀ {n : ℕ} (T : Tournament n), WalkGood 2 4 T ↔ HasGridEmbedding T 2 3) ∧
    (∀ {n : ℕ} (T : Tournament n), WalkGood 3 3 T ↔ HasGridEmbedding T 3 2) ∧
    -- 2. Exact isomorphism-class counts for (2, 3): [1, 1, 1, 1]
    ([walkGoodClassCount 2 3 1, walkGoodClassCount 2 3 2,
      walkGoodClassCount 2 3 3, walkGoodClassCount 2 3 4] = [1, 1, 1, 1]) ∧
    -- 3. Exact isomorphism-class counts for (2, 4): [1, 1, 2, 4, 11, 43, 75, 43]
    ([walkGoodClassCount 2 4 1, walkGoodClassCount 2 4 2, walkGoodClassCount 2 4 3,
      walkGoodClassCount 2 4 4, walkGoodClassCount 2 4 5, walkGoodClassCount 2 4 6,
      walkGoodClassCount 2 4 7, walkGoodClassCount 2 4 8] = [1, 1, 2, 4, 11, 43, 75, 43]) ∧
    -- 4. Exact isomorphism-class counts for (3, 3): [1, 1, 2, 4, 11, 39, 116, 185, 107]
    ([walkGoodClassCount 3 3 1, walkGoodClassCount 3 3 2, walkGoodClassCount 3 3 3,
      walkGoodClassCount 3 3 4, walkGoodClassCount 3 3 5, walkGoodClassCount 3 3 6,
      walkGoodClassCount 3 3 7, walkGoodClassCount 3 3 8, walkGoodClassCount 3 3 9] =
        [1, 1, 2, 4, 11, 39, 116, 185, 107]) ∧
    -- 5. Zero walk-good tournaments beyond maximal order
    (∀ {n : ℕ} (_ : 5 ≤ n) (T : Tournament n), ¬ WalkGood 2 3 T) ∧
    (∀ {n : ℕ} (_ : 9 ≤ n) (T : Tournament n), ¬ WalkGood 2 4 T) ∧
    (∀ {n : ℕ} (_ : 10 ≤ n) (T : Tournament n), ¬ WalkGood 3 3 T) ∧
    -- 6. Extremal order characterizations (43 on [2]^3 and 107 on [3]^2)
    (∀ T : Tournament 8, WalkGood 2 4 T ↔ IsGridTournament T 2 3) ∧
    (∀ T : Tournament 9, WalkGood 3 3 T ↔ IsGridTournament T 3 2) := by
  refine ⟨fun T => walkGood_iff_gridEmbedding_2_3 T,
          fun T => walkGood_iff_gridEmbedding_2_4 T,
          fun T => walkGood_iff_gridEmbedding_3_3 T,
          ?_, ?_, ?_,
          fun hn T => no_walkGood_2_3_of_ge_5 hn T,
          fun hn T => no_walkGood_2_4_of_ge_9 hn T,
          fun hn T => no_walkGood_3_3_of_ge_10 hn T,
          extremal_walkGood_iff_isGridTournament_2_4,
          extremal_walkGood_iff_isGridTournament_3_3⟩
  · simp only [walkGoodClassCount,
      (card_walkGood_classes_2_3 (by omega : 1 ≤ 4)).2,
      (card_walkGood_classes_2_3 (by omega : 2 ≤ 4)).2,
      (card_walkGood_classes_2_3 (by omega : 3 ≤ 4)).2,
      (card_walkGood_classes_2_3 (by omega : 4 ≤ 4)).2]
  · simp only [walkGoodClassCount,
      card_walkGood_classes_2_4_1.2, card_walkGood_classes_2_4_2.2,
      card_walkGood_classes_2_4_3.2, card_walkGood_classes_2_4_4.2,
      card_walkGood_classes_2_4_5.2, card_walkGood_classes_2_4_6.2,
      card_walkGood_classes_2_4_7.2, card_walkGood_classes_2_4_8.2]
  · simp only [walkGoodClassCount,
      card_walkGood_classes_3_3_1.2, card_walkGood_classes_3_3_2.2,
      card_walkGood_classes_3_3_3.2, card_walkGood_classes_3_3_4.2,
      card_walkGood_classes_3_3_5.2, card_walkGood_classes_3_3_6.2,
      card_walkGood_classes_3_3_7.2, card_walkGood_classes_3_3_8.2,
      card_walkGood_classes_3_3_9.2]

end TournamentEdgeColor.MaxLean
