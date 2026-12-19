/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor
import Mathlib.Tactic

/-!
# Sanity tests for `TournamentEdgeColor`

Affirmative and negative tests for every definition of the Challenge, and a non-vacuity
witness (`∃ …, True` with exactly the hypotheses of the theorem) for every compared theorem
that has hypotheses.

Parameter convention: `(k, l)` is (monochromatic length, rainbow length), so the companion
paper's `t(ℓ, k)` is `t_walk k l` here.
-/

@[expose] public section

namespace TournamentEdgeColor.Sanity
open TournamentEdgeColor MaxLean

/-! ## Fixtures -/

/-- The transitive tournament on `Fin n`: `u → v` iff `u < v`. -/
abbrev transT (n : ℕ) : Tournament n where
  edge u v := u < v
  irrefl u := lt_irrefl u
  asym _ _ h := lt_asymm h
  complete _ _ h := lt_or_gt_of_ne h

/-- The reversed transitive tournament on `Fin n`: `u → v` iff `v < u`. -/
abbrev revT (n : ℕ) : Tournament n where
  edge u v := v < u
  irrefl u := lt_irrefl u
  asym _ _ h := lt_asymm h
  complete _ _ h := (lt_or_gt_of_ne h).symm

/-- The directed 3-cycle `0 → 1 → 2 → 0`. -/
abbrev cyc3 : Tournament 3 where
  edge u v := v = u + 1
  irrefl := by show ∀ u : Fin 3, ¬u = u + 1; decide
  asym := by show ∀ u v : Fin 3, v = u + 1 → ¬u = v + 1; decide
  complete := by show ∀ u v : Fin 3, u ≠ v → v = u + 1 ∨ u = v + 1; decide

/-- The walk `0 → 1` in `transT 2`. -/
def walk01 : DirWalk (transT 2) 1 := ⟨id, fun _ => Fin.castSucc_lt_succ⟩

/-- The walk `0 → 1 → 2` in `transT 3`. -/
def walk012 : DirWalk (transT 3) 2 := ⟨id, fun _ => Fin.castSucc_lt_succ⟩

/-- The path `0 → 1` in `transT 2`. -/
def path01 : DirPath (transT 2) 1 := ⟨walk01, Function.injective_id⟩

/-- The path `0 → 1 → 2` in `transT 3`. -/
def path012 : DirPath (transT 3) 2 := ⟨walk012, Function.injective_id⟩

/-! ## Hypothesis-satisfiability witnesses -/

theorem lexGrid_lower_bound_nonvacuous : ∃ (k l : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ l), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem lexGrid_lower_bound_path_nonvacuous : ∃ (k l : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ l), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem bounded_palette_iff_gridEmbedding_nonvacuous :
    ∃ (n k d : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ d) (_ : Tournament n), True :=
  ⟨2, 2, 1, by norm_num, le_rfl, transT 2, trivial⟩

/-- `ColorReductionHolds 2 3` is proved (`colorReduction_23_24_33`), so the hypothesis of
`cr_implies_conj_1_7` is met at `(k, l) = (2, 3)`. -/
theorem cr_implies_conj_1_7_nonvacuous :
    ∃ (k l : ℕ) (_ : 1 ≤ k) (_ : 2 ≤ l) (_ : ColorReductionHolds k l), True :=
  ⟨2, 3, by norm_num, by norm_num, colorReduction_23_24_33.1, trivial⟩

theorem exact_k_1_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem exact_1_l_nonvacuous : ∃ (l : ℕ) (_ : 1 ≤ l), True :=
  ⟨1, le_rfl, trivial⟩

theorem exact_k_2_nonvacuous : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem extremal_walkGood_iff_isGridTournament_2_4_nonvacuous : ∃ (_ : Tournament 8), True :=
  ⟨transT 8, trivial⟩

theorem extremal_walkGood_iff_isGridTournament_3_3_nonvacuous : ∃ (_ : Tournament 9), True :=
  ⟨transT 9, trivial⟩

theorem tourneyIso_equiv_nonvacuous : ∃ (_ : ℕ), True :=
  ⟨3, trivial⟩

/-- Reversal `i ↦ 2 - i` is an isomorphism from the transitive tournament
on `Fin 3` to its reverse, so the `TourneyIso` hypothesis is satisfiable. -/
theorem walkGood_iff_of_iso_nonvacuous :
    ∃ (n _k _l : ℕ) (T₁ T₂ : Tournament n) (_ : TourneyIso T₁ T₂), True :=
  ⟨3, 2, 2, transT 3, revT 3, ⟨Fin.revPerm, fun _ _ => by simp⟩, trivial⟩

/-! ## Tournaments, walks and paths -/

theorem tournament_affirm : ∃ T : Tournament 2, T.edge 0 1 :=
  ⟨transT 2, show (0 : Fin 2) < 1 by decide⟩

/-- A one-vertex tournament has no arc. -/
theorem tournament_negate : ∀ (T : Tournament 1) (u v : Fin 1), ¬T.edge u v := by
  intro T u v
  obtain rfl : u = v := Subsingleton.elim u v
  exact T.irrefl u

theorem dirWalk_affirm : Nonempty (DirWalk (transT 2) 1) := ⟨walk01⟩

/-- A walk of length 2 in a transitive tournament needs 3 vertices. -/
theorem dirWalk_negate : ¬Nonempty (DirWalk (transT 2) 2) := by
  rintro ⟨w⟩
  have h0 : w.vert 0 < w.vert 1 := w.step 0
  have h1 : w.vert 1 < w.vert 2 := w.step 1
  have h2 := (w.vert 2).isLt
  rw [Fin.lt_def] at h0 h1
  omega

theorem dirPath_affirm : Nonempty (DirPath (transT 2) 1) := ⟨path01⟩

/-- The 3-cycle has a closed walk of length 3 but no path of length 3. -/
theorem dirPath_negate : ¬Nonempty (DirPath cyc3 3) := by
  rintro ⟨p⟩
  have := Fintype.card_le_of_injective p.vert p.inj
  simp at this

/-! ## Monochromatic and rainbow walks and paths -/

theorem hasMonoWalk_affirm : HasMonoWalk (transT 2) (fun _ _ => (0 : Fin 1)) 1 :=
  ⟨walk01, 0, fun _ => rfl⟩

theorem hasMonoWalk_negate : ¬HasMonoWalk (transT 2) (fun _ _ => (0 : Fin 1)) 2 :=
  fun ⟨w, _, _⟩ => dirWalk_negate ⟨w⟩

theorem hasMonoPath_affirm : HasMonoPath (transT 2) (fun _ _ => (0 : Fin 1)) 1 :=
  ⟨path01, 0, fun _ => rfl⟩

theorem hasMonoPath_negate : ¬HasMonoPath (transT 2) (fun _ _ => (0 : Fin 1)) 2 :=
  fun ⟨p, _, _⟩ => dirWalk_negate ⟨p.toDirWalk⟩

/-- Colouring each arc by its tail makes `0 → 1 → 2` rainbow. -/
theorem hasRainbowWalk_affirm : HasRainbowWalk (transT 3) (fun u _ => u) 2 :=
  ⟨walk012, fun i j h => by simpa [walk012] using h⟩

theorem hasRainbowWalk_negate : ¬HasRainbowWalk (transT 3) (fun _ _ => (0 : Fin 1)) 2 :=
  fun ⟨_, hw⟩ => hw 0 1 (by decide) rfl

theorem hasRainbowPath_affirm : HasRainbowPath (transT 3) (fun u _ => u) 2 :=
  ⟨path012, fun i j h => by simpa [path012, walk012] using h⟩

theorem hasRainbowPath_negate : ¬HasRainbowPath (transT 3) (fun _ _ => (0 : Fin 1)) 2 :=
  fun ⟨_, hp⟩ => hp 0 1 (by decide) rfl

theorem avoidsWalk_affirm : AvoidsWalk 2 2 (transT 2) (fun _ _ => (0 : Fin 1)) :=
  ⟨hasMonoWalk_negate, fun ⟨w, _⟩ => dirWalk_negate ⟨w⟩⟩

theorem avoidsWalk_negate : ¬AvoidsWalk 1 2 (transT 2) (fun _ _ => (0 : Fin 1)) :=
  fun h => h.1 hasMonoWalk_affirm

theorem avoidsPath_affirm : AvoidsPath 2 2 (transT 2) (fun _ _ => (0 : Fin 1)) :=
  ⟨hasMonoPath_negate, fun ⟨p, _⟩ => dirWalk_negate ⟨p.toDirWalk⟩⟩

theorem avoidsPath_negate : ¬AvoidsPath 1 2 (transT 2) (fun _ _ => (0 : Fin 1)) :=
  fun h => h.1 hasMonoPath_affirm

/-! ## Thresholds -/

theorem existsAvoidingWalk_affirm : ExistsAvoidingWalk 2 2 2 :=
  ⟨transT 2, Fin 1, _, avoidsWalk_affirm⟩

/-- Every 2-vertex tournament has an arc, which is a rainbow walk of length 1. -/
theorem existsAvoidingWalk_negate : ¬ExistsAvoidingWalk 2 3 1 :=
  (exact_k_1 (k := 3) (by norm_num)).1.2

theorem existsAvoidingPath_affirm : ExistsAvoidingPath 2 2 2 :=
  ⟨transT 2, Fin 1, _, avoidsPath_affirm⟩

theorem existsAvoidingPath_negate : ¬ExistsAvoidingPath 2 3 1 :=
  (exact_k_1 (k := 3) (by norm_num)).2.1.2

theorem isExactWalkThreshold_affirm : IsExactWalkThreshold 3 1 1 :=
  (exact_k_1 (k := 3) (by norm_num)).1

theorem isExactWalkThreshold_negate : ¬IsExactWalkThreshold 3 1 2 :=
  fun h => existsAvoidingWalk_negate h.1

theorem isExactPathThreshold_affirm : IsExactPathThreshold 3 1 1 :=
  (exact_k_1 (k := 3) (by norm_num)).2.1

theorem isExactPathThreshold_negate : ¬IsExactPathThreshold 3 1 2 :=
  fun h => existsAvoidingPath_negate h.1

theorem t_walk_affirm : t_walk 2 4 = 8 := thm_t_2_4_unconditional.2.2.1

theorem t_walk_negate : t_walk 2 4 ≠ 7 := by rw [t_walk_affirm]; decide

theorem t_path_affirm : t_path 3 3 = 9 := thm_t_3_3_unconditional.2.2.2

theorem t_path_negate : t_path 3 3 ≠ 10 := by rw [t_path_affirm]; decide

/-! ## Grids and colour reduction -/

theorem gridPoint_affirm : Fintype.card (GridPoint 2 3) = 8 := by simp [GridPoint]

theorem gridPoint_negate : Fintype.card (GridPoint 2 3) ≠ 9 := by simp [GridPoint]

theorem isGridEmbedding_affirm : IsGridEmbedding (transT 2) 2 1 (fun v _ => v) :=
  ⟨fun _ _ h => congrFun h 0, fun _ _ h => ⟨0, h⟩⟩

/-- A constant placement is not injective. -/
theorem isGridEmbedding_negate : ¬IsGridEmbedding (transT 2) 2 1 (fun _ _ => 0) :=
  fun h => absurd (h.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)

theorem hasGridEmbedding_affirm : HasGridEmbedding (transT 2) 2 1 :=
  ⟨_, isGridEmbedding_affirm⟩

/-- In dimension 1 every arc increases the single coordinate, so no directed cycle embeds. -/
theorem hasGridEmbedding_negate : ¬HasGridEmbedding cyc3 3 1 := by
  rintro ⟨φ, -, h⟩
  obtain ⟨j0, h0⟩ := h 0 1 rfl
  obtain ⟨j1, h1⟩ := h 1 2 rfl
  obtain ⟨j2, h2⟩ := h 2 0 rfl
  rw [Subsingleton.elim j0 0] at h0
  rw [Subsingleton.elim j1 0] at h1
  rw [Subsingleton.elim j2 0] at h2
  omega

theorem isGridTournament_affirm : IsGridTournament (transT 2) 2 1 :=
  ⟨by norm_num, hasGridEmbedding_affirm⟩

theorem isGridTournament_negate : ¬IsGridTournament (transT 2) 2 2 :=
  fun h => absurd h.1 (by norm_num)

theorem colorReductionHolds_affirm : ColorReductionHolds 2 3 := colorReduction_23_24_33.1

/-- The one-vertex tournament avoids `(2, 1)` with one colour, but no colouring uses
`Fin (1 - 1) = Fin 0`. -/
theorem colorReductionHolds_negate : ¬ColorReductionHolds 2 1 := by
  intro h
  have hA : AvoidsWalk 2 1 (transT 1) (fun _ _ => (0 : Fin 1)) :=
    ⟨fun ⟨w, _, _⟩ => tournament_negate _ _ _ (w.step 0),
      fun ⟨w, _⟩ => tournament_negate _ _ _ (w.step 0)⟩
  obtain ⟨c', -⟩ := h (transT 1) ⟨Fin 1, _, hA⟩
  exact (c' 0 0).elim0

/-! ## Isomorphism classes -/

theorem tourneyIso_affirm : TourneyIso (transT 3) (revT 3) :=
  ⟨Fin.revPerm, fun _ _ => by simp⟩

/-- The transitive tournament has no directed cycle; the 3-cycle is one. -/
theorem tourneyIso_negate : ¬TourneyIso (transT 3) cyc3 := by
  rintro ⟨e, he⟩
  have h01 : e 0 < e 1 := (he 0 1).2 rfl
  have h12 : e 1 < e 2 := (he 1 2).2 rfl
  have h20 : e 2 < e 0 := (he 2 0).2 rfl
  exact lt_asymm (h01.trans h12) h20

theorem tourneySetoid_affirm : (tourneySetoid 3).r (transT 3) (revT 3) := tourneyIso_affirm

theorem tourneySetoid_negate : ¬(tourneySetoid 3).r (transT 3) cyc3 := tourneyIso_negate

/-- The type argument is written explicitly so that the elaborated statement
names `TourneyClass` itself rather than its unfolding `Quotient (tourneySetoid 3)`. -/
theorem tourneyClass_affirm :
    @Eq (TourneyClass 3) (Quotient.mk _ (transT 3)) (Quotient.mk _ (revT 3)) :=
  Quotient.sound tourneyIso_affirm

theorem tourneyClass_negate :
    ¬@Eq (TourneyClass 3) (Quotient.mk _ (transT 3)) (Quotient.mk _ cyc3) :=
  fun h => tourneyIso_negate (Quotient.exact h)

theorem walkGood_affirm : WalkGood 2 2 (transT 2) := ⟨Fin 1, _, avoidsWalk_affirm⟩

theorem walkGood_negate : ¬WalkGood 2 2 (transT 3) :=
  fun ⟨C, c, h⟩ => (exact_k_2 (k := 2) (by norm_num)).1.2 ⟨transT 3, C, c, h⟩

theorem classPred_affirm :
    ClassPred (WalkGood 2 2) (fun h => walkGood_iff_of_iso h)
      (Quotient.mk _ (transT 2) : TourneyClass 2) :=
  walkGood_affirm

theorem classPred_negate :
    ¬ClassPred (WalkGood 2 2) (fun h => walkGood_iff_of_iso h)
      (Quotient.mk _ (transT 3) : TourneyClass 3) :=
  walkGood_negate

theorem walkGoodClassCount_affirm : walkGoodClassCount 2 4 6 = 43 := by
  have h := prop_grid_classification_unconditional.2.2.2.2.1
  simp only [List.cons.injEq] at h
  exact h.2.2.2.2.2.1

theorem walkGoodClassCount_negate : walkGoodClassCount 2 4 6 ≠ 44 := by
  rw [walkGoodClassCount_affirm]; decide

end TournamentEdgeColor.Sanity
