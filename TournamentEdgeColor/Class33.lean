/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.Obs33
public import TournamentEdgeColor.Bad33W
public import TournamentEdgeColor.NonIsoCheck
public import TournamentEdgeColor.Ext33_01
public import TournamentEdgeColor.Ext33_02
public import TournamentEdgeColor.Ext33_03
public import TournamentEdgeColor.Ext33_04
public import TournamentEdgeColor.Ext33_05
public import TournamentEdgeColor.Ext33_06
public import TournamentEdgeColor.Ext33_07
public import TournamentEdgeColor.Ext33_08
public import TournamentEdgeColor.Ext33_09
public import TournamentEdgeColor.Ext33_10
public import TournamentEdgeColor.Ext33_11
public import TournamentEdgeColor.Ext33_12
public import TournamentEdgeColor.Ext33_13
public import TournamentEdgeColor.Ext33_14
public import TournamentEdgeColor.Ext33_15
public import TournamentEdgeColor.Ext33_16
public import TournamentEdgeColor.Ext33_17
public import TournamentEdgeColor.Ext33_18
public import TournamentEdgeColor.Ext33_19
public import TournamentEdgeColor.Ext33_20
public import TournamentEdgeColor.Ext33_21
public import TournamentEdgeColor.Ext33_22
public import TournamentEdgeColor.Ext33_23
public import TournamentEdgeColor.Ext33_24
import Mathlib.Tactic

@[expose] public section
namespace TournamentEdgeColor.MaxLean

open TournamentEdgeColor

theorem pathGood33_complete_1 : ∀ T : Tournament 1, PathGood 3 3 T → ∃ g ∈ good33P_1, TourneyIso T (codeToTourney 1 g) :=
  fun T _ => ⟨0, by simp [good33P_1], tourney_one_iso T⟩

theorem pathGood33_complete_2 : ∀ T : Tournament 2, PathGood 3 3 T → ∃ g ∈ good33P_2, TourneyIso T (codeToTourney 2 g) := by
  refine pathGood_step pathGood33_complete_1 fun g hg => ?_
  simp only [good33P_1, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_2_sound ext33_1_0 ext33_1_0_ok mask hpg⟩

theorem pathGood33_complete_3 : ∀ T : Tournament 3, PathGood 3 3 T → ∃ g ∈ good33P_3, TourneyIso T (codeToTourney 3 g) := by
  refine pathGood_step pathGood33_complete_2 fun g hg => ?_
  simp only [good33P_2, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_3_sound ext33_2_0 ext33_2_0_ok mask hpg⟩

theorem pathGood33_complete_4 : ∀ T : Tournament 4, PathGood 3 3 T → ∃ g ∈ good33P_4, TourneyIso T (codeToTourney 4 g) := by
  refine pathGood_step pathGood33_complete_3 fun g hg => ?_
  simp only [good33P_3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_4_sound ext33_3_0 ext33_3_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_4_sound ext33_3_1 ext33_3_1_ok mask hpg⟩

theorem pathGood33_complete_5 : ∀ T : Tournament 5, PathGood 3 3 T → ∃ g ∈ good33P_5, TourneyIso T (codeToTourney 5 g) := by
  refine pathGood_step pathGood33_complete_4 fun g hg => ?_
  simp only [good33P_4, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_5_sound ext33_4_0 ext33_4_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_5_sound ext33_4_1 ext33_4_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_5_sound ext33_4_2 ext33_4_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_5_sound ext33_4_3 ext33_4_3_ok mask hpg⟩

theorem pathGood33_complete_6 : ∀ T : Tournament 6, PathGood 3 3 T → ∃ g ∈ good33P_6, TourneyIso T (codeToTourney 6 g) := by
  refine pathGood_step pathGood33_complete_5 fun g hg => ?_
  simp only [good33P_5, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_0 ext33_5_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_1 ext33_5_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_2 ext33_5_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_3 ext33_5_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_4 ext33_5_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_5 ext33_5_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_6 ext33_5_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_7 ext33_5_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_8 ext33_5_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_9 ext33_5_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_6_sound ext33_5_10 ext33_5_10_ok mask hpg⟩

theorem pathGood33_complete_7 : ∀ T : Tournament 7, PathGood 3 3 T → ∃ g ∈ good33P_7, TourneyIso T (codeToTourney 7 g) := by
  refine pathGood_step pathGood33_complete_6 fun g hg => ?_
  simp only [good33P_6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_0 ext33_6_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_1 ext33_6_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_2 ext33_6_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_3 ext33_6_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_4 ext33_6_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_5 ext33_6_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_6 ext33_6_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_7 ext33_6_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_8 ext33_6_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_9 ext33_6_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_10 ext33_6_10_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_11 ext33_6_11_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_12 ext33_6_12_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_13 ext33_6_13_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_14 ext33_6_14_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_15 ext33_6_15_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_16 ext33_6_16_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_17 ext33_6_17_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_18 ext33_6_18_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_19 ext33_6_19_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_20 ext33_6_20_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_21 ext33_6_21_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_22 ext33_6_22_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_23 ext33_6_23_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_24 ext33_6_24_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_25 ext33_6_25_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_26 ext33_6_26_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_27 ext33_6_27_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_28 ext33_6_28_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_29 ext33_6_29_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_30 ext33_6_30_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_31 ext33_6_31_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_32 ext33_6_32_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_33 ext33_6_33_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_34 ext33_6_34_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_35 ext33_6_35_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_36 ext33_6_36_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_37 ext33_6_37_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_38 ext33_6_38_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_39 ext33_6_39_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_7_sound ext33_6_40 ext33_6_40_ok mask hpg⟩

theorem pathGood33_complete_8 : ∀ T : Tournament 8, PathGood 3 3 T → ∃ g ∈ good33P_8, TourneyIso T (codeToTourney 8 g) := by
  refine pathGood_step pathGood33_complete_7 fun g hg => ?_
  simp only [good33P_7, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_0 ext33_7_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_1 ext33_7_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_2 ext33_7_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_3 ext33_7_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_4 ext33_7_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_5 ext33_7_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_6 ext33_7_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_7 ext33_7_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_8 ext33_7_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_9 ext33_7_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_10 ext33_7_10_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_11 ext33_7_11_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_12 ext33_7_12_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_13 ext33_7_13_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_14 ext33_7_14_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_15 ext33_7_15_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_16 ext33_7_16_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_17 ext33_7_17_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_18 ext33_7_18_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_19 ext33_7_19_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_20 ext33_7_20_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_21 ext33_7_21_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_22 ext33_7_22_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_23 ext33_7_23_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_24 ext33_7_24_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_25 ext33_7_25_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_26 ext33_7_26_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_27 ext33_7_27_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_28 ext33_7_28_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_29 ext33_7_29_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_30 ext33_7_30_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_31 ext33_7_31_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_32 ext33_7_32_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_33 ext33_7_33_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_34 ext33_7_34_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_35 ext33_7_35_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_36 ext33_7_36_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_37 ext33_7_37_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_38 ext33_7_38_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_39 ext33_7_39_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_40 ext33_7_40_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_41 ext33_7_41_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_42 ext33_7_42_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_43 ext33_7_43_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_44 ext33_7_44_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_45 ext33_7_45_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_46 ext33_7_46_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_47 ext33_7_47_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_48 ext33_7_48_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_49 ext33_7_49_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_50 ext33_7_50_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_51 ext33_7_51_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_52 ext33_7_52_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_53 ext33_7_53_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_54 ext33_7_54_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_55 ext33_7_55_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_56 ext33_7_56_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_57 ext33_7_57_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_58 ext33_7_58_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_59 ext33_7_59_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_60 ext33_7_60_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_61 ext33_7_61_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_62 ext33_7_62_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_63 ext33_7_63_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_64 ext33_7_64_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_65 ext33_7_65_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_66 ext33_7_66_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_67 ext33_7_67_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_68 ext33_7_68_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_69 ext33_7_69_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_70 ext33_7_70_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_71 ext33_7_71_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_72 ext33_7_72_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_73 ext33_7_73_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_74 ext33_7_74_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_75 ext33_7_75_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_76 ext33_7_76_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_77 ext33_7_77_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_78 ext33_7_78_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_79 ext33_7_79_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_80 ext33_7_80_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_81 ext33_7_81_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_82 ext33_7_82_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_83 ext33_7_83_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_84 ext33_7_84_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_85 ext33_7_85_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_86 ext33_7_86_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_87 ext33_7_87_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_88 ext33_7_88_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_89 ext33_7_89_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_90 ext33_7_90_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_91 ext33_7_91_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_92 ext33_7_92_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_93 ext33_7_93_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_94 ext33_7_94_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_95 ext33_7_95_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_96 ext33_7_96_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_97 ext33_7_97_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_98 ext33_7_98_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_99 ext33_7_99_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_100 ext33_7_100_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_101 ext33_7_101_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_102 ext33_7_102_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_103 ext33_7_103_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_104 ext33_7_104_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_105 ext33_7_105_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_106 ext33_7_106_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_107 ext33_7_107_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_108 ext33_7_108_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_109 ext33_7_109_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_110 ext33_7_110_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_111 ext33_7_111_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_112 ext33_7_112_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_113 ext33_7_113_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_114 ext33_7_114_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_115 ext33_7_115_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_116 ext33_7_116_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_117 ext33_7_117_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_118 ext33_7_118_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_119 ext33_7_119_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_120 ext33_7_120_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_8_sound ext33_7_121 ext33_7_121_ok mask hpg⟩

-- Split 198-element `good33P_8` into three 66-element chunks and 185-element `good33W_8`
-- by median 3-round WL key into `93 + 92` halves so every tactic stays well below default `maxRecDepth`.
def good33P_8_1 : List ℕ := [0, 2, 16, 17, 80, 1040, 129, 2049, 256, 260, 261, 268, 2304, 2305, 3328, 65792, 66816, 4100, 4101, 4108, 4164, 4226, 131076, 131077, 131084, 131140, 132100, 131202, 133122, 556, 8192, 8194, 8209, 8224, 8228, 8229, 8236, 8292, 8352, 8353, 139264, 139268, 139269, 139276, 139280, 139281, 139282, 204800, 8396800, 8462336, 262161, 262176, 262180, 262181, 262188, 262244, 263204, 262304, 262305, 264224, 264225, 266252, 266256, 266257, 266258, 270384]
def good33P_8_2 : List ℕ := [270385, 16777248, 16777252, 16777376, 16779296, 16842784, 16781328, 16908304, 16708, 16770, 16996, 17056, 17057, 17058, 278864, 279152, 524288, 524290, 524304, 524305, 524368, 524417, 524548, 524549, 524556, 524612, 524674, 524800, 524802, 524817, 526849, 524832, 524836, 524837, 524900, 524960, 524961, 524962, 526880, 528896, 528900, 528901, 532816, 533104, 17301504, 17301536, 17301540, 17301664, 17301760, 17301764, 17301776, 541584, 542608, 33554692, 33554944, 33554976, 33554980, 33555104, 33557024, 33620512, 33559040, 33559044, 33686016, 33686020, 33816736, 33816832]
def good33P_8_3 : List ℕ := [33816836, 33816848, 34079488, 34079492, 1058848, 1060880, 1066244, 1067266, 1067521, 1066532, 1067552, 1067553, 1069568, 1069572, 1069580, 1069584, 1069585, 1073712, 1073713, 34613504, 34622208, 67108864, 67108866, 67108880, 67108881, 67109120, 67109124, 67111168, 67112964, 67117088, 67117092, 67117216, 67119136, 67121168, 67125248, 67125250, 67125264, 67125508, 67256324, 67125760, 67125792, 67125796, 67127840, 67129856, 67129860, 67129872, 67387392, 67387424, 67387428, 67643648, 67652352, 68186368, 68251904, 135340064, 135405584, 135413764, 135348768, 135414272, 135414276, 135544832, 135544864, 135544992, 135545088, 135545092, 135807744, 135807748]

theorem good33P_8_split : good33P_8 = good33P_8_1 ++ (good33P_8_2 ++ good33P_8_3) := by
  have h1 : good33P_8.take 66 = good33P_8_1 := by decide
  have h2 : (good33P_8.drop 66).take 66 = good33P_8_2 := by decide
  have h3 : (good33P_8.drop 66).drop 66 = good33P_8_3 := by decide
  rw [← h1, ← h2, ← h3, List.take_append_drop, List.take_append_drop]

def pivot33W_8 : List ℕ := [0, 4295032833, 8589938705, 12901679121, 17448308993, 21474906385, 25770918161, 30082601233]
def good33W_8_a : List ℕ := [0, 67108864, 524288, 67125248, 8192, 67125760, 524800, 33554944, 67387392, 135544832, 17301504, 256, 67109120, 67125792, 524832, 33554976, 8224, 67117088, 67387424, 262176, 135544864, 17301760, 16777248, 17301536, 135807744, 34079488, 528896, 33559040, 135545088, 33816832, 1069568, 67129856, 139264, 135414272, 33686016, 16, 67108880, 524304, 67125264, 67125796, 524836, 33554980, 8228, 67117092, 67387428, 262180, 17301764, 16777252, 17301540, 260, 67109124, 67125508, 524548, 33554692, 135807748, 34079492, 528900, 33559044, 135545092, 33816836, 4100, 67112964, 67256324, 1069572, 67129860, 139280, 131076, 135413764, 139268, 135414276, 33686020, 1073712, 270384, 8352, 67117216, 262304, 16777376, 33816848, 17301776, 1069584, 67129872, 1060880, 67121168, 266256, 16781328, 135405584, 16908304, 17056, 524960, 33555104, 526880, 33557024, 135544992]
def good33W_8_b : List ℕ := [33816736, 17301664, 34613504, 34622208, 2304, 67111168, 1067552, 67127840, 1058848, 67119136, 264224, 16779296, 67652352, 67643648, 65792, 135348768, 33620512, 135340064, 16842784, 2, 524290, 8194, 524802, 524837, 8229, 262181, 261, 524549, 528901, 4101, 139281, 131077, 139269, 17, 524305, 524817, 8209, 262161, 1073713, 270385, 8353, 262305, 1069585, 266257, 129, 524417, 526849, 17057, 524961, 2049, 1067521, 1067553, 264225, 268, 524556, 4108, 131084, 266258, 139282, 17058, 524962, 16770, 524674, 4226, 131202, 1067266, 133122, 556, 8236, 262188, 8292, 262244, 1069580, 266252, 139276, 278864, 279152, 80, 524368, 16996, 524900, 16708, 524612, 4164, 131140, 533104, 532816, 1040, 1066532, 263204, 1066244, 132100]

theorem list_mem_of_split3 {α : Type} {x : α} {a b c : List α} (h : x ∈ a ++ (b ++ c)) :
    x ∈ a ∨ x ∈ b ∨ x ∈ c := by
  rcases List.mem_append.1 h with ha | hbc
  · exact Or.inl ha
  · rcases List.mem_append.1 hbc with hb | hc
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)

theorem pairwise_append_of_pivot {n : ℕ} {A B : List ℕ} {piv : List ℕ}
    (hA : checkPairwiseNoIsoOmlogm n A = true)
    (hB : checkPairwiseNoIsoOmlogm n B = true)
    (hAlt : A.all (fun c => listNatLt (wlKey n c) piv) = true)
    (hBge : B.all (fun c => listNatLe piv (wlKey n c)) = true) :
    ∀ (i j : Fin (A ++ B).length), i ≠ j →
      ¬ TourneyIso (codeToTourney n (A ++ B)[i.val]) (codeToTourney n (A ++ B)[j.val]) := by
  have hpwA : A.Pairwise (fun x y => ¬ TourneyIso (codeToTourney n x) (codeToTourney n y)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    exact pairwise_not_tourneyIso_of_checkOmlogm hA ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
  have hpwB : B.Pairwise (fun x y => ¬ TourneyIso (codeToTourney n x) (codeToTourney n y)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    exact pairwise_not_tourneyIso_of_checkOmlogm hB ⟨i, hi⟩ ⟨j, hj⟩ (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))
  have hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ TourneyIso (codeToTourney n a) (codeToTourney n b) := by
    intro a ha b hb hiso
    have hlt := List.all_eq_true.1 hAlt a ha
    have hge := List.all_eq_true.1 hBge b hb
    have hab := listNatLt_of_lt_le hlt hge
    rw [wlKey_eq_of_iso hiso, listNatLt_irrefl] at hab
    cases hab
  have hpw : (A ++ B).Pairwise (fun x y => ¬ TourneyIso (codeToTourney n x) (codeToTourney n y)) :=
    List.pairwise_append.2 ⟨hpwA, hpwB, hcross⟩
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact (List.pairwise_iff_getElem.1 hpw) i.val j.val i.isLt j.isLt hlt
  · intro hiso
    exact (List.pairwise_iff_getElem.1 hpw) j.val i.val j.isLt i.isLt hgt (tourneyIso_symm hiso)


theorem pathGood33_complete_9 : ∀ T : Tournament 9, PathGood 3 3 T → ∃ g ∈ good33P_9, TourneyIso T (codeToTourney 9 g) := by
  refine pathGood_step pathGood33_complete_8 fun g hg => ?_
  rw [good33P_8_split] at hg
  rcases list_mem_of_split3 hg with hg | hg | hg
  · simp only [good33P_8_1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_0 ext33_8_0_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_1 ext33_8_1_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_2 ext33_8_2_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_3 ext33_8_3_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_4 ext33_8_4_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_5 ext33_8_5_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_6 ext33_8_6_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_7 ext33_8_7_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_8 ext33_8_8_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_9 ext33_8_9_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_10 ext33_8_10_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_11 ext33_8_11_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_12 ext33_8_12_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_13 ext33_8_13_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_14 ext33_8_14_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_15 ext33_8_15_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_16 ext33_8_16_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_17 ext33_8_17_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_18 ext33_8_18_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_19 ext33_8_19_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_20 ext33_8_20_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_21 ext33_8_21_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_22 ext33_8_22_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_23 ext33_8_23_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_24 ext33_8_24_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_25 ext33_8_25_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_26 ext33_8_26_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_27 ext33_8_27_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_28 ext33_8_28_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_29 ext33_8_29_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_30 ext33_8_30_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_31 ext33_8_31_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_32 ext33_8_32_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_33 ext33_8_33_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_34 ext33_8_34_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_35 ext33_8_35_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_36 ext33_8_36_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_37 ext33_8_37_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_38 ext33_8_38_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_39 ext33_8_39_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_40 ext33_8_40_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_41 ext33_8_41_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_42 ext33_8_42_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_43 ext33_8_43_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_44 ext33_8_44_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_45 ext33_8_45_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_46 ext33_8_46_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_47 ext33_8_47_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_48 ext33_8_48_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_49 ext33_8_49_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_50 ext33_8_50_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_51 ext33_8_51_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_52 ext33_8_52_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_53 ext33_8_53_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_54 ext33_8_54_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_55 ext33_8_55_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_56 ext33_8_56_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_57 ext33_8_57_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_58 ext33_8_58_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_59 ext33_8_59_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_60 ext33_8_60_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_61 ext33_8_61_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_62 ext33_8_62_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_63 ext33_8_63_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_64 ext33_8_64_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_65 ext33_8_65_ok mask hpg⟩
  · simp only [good33P_8_2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_66 ext33_8_66_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_67 ext33_8_67_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_68 ext33_8_68_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_69 ext33_8_69_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_70 ext33_8_70_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_71 ext33_8_71_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_72 ext33_8_72_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_73 ext33_8_73_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_74 ext33_8_74_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_75 ext33_8_75_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_76 ext33_8_76_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_77 ext33_8_77_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_78 ext33_8_78_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_79 ext33_8_79_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_80 ext33_8_80_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_81 ext33_8_81_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_82 ext33_8_82_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_83 ext33_8_83_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_84 ext33_8_84_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_85 ext33_8_85_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_86 ext33_8_86_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_87 ext33_8_87_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_88 ext33_8_88_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_89 ext33_8_89_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_90 ext33_8_90_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_91 ext33_8_91_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_92 ext33_8_92_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_93 ext33_8_93_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_94 ext33_8_94_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_95 ext33_8_95_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_96 ext33_8_96_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_97 ext33_8_97_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_98 ext33_8_98_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_99 ext33_8_99_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_100 ext33_8_100_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_101 ext33_8_101_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_102 ext33_8_102_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_103 ext33_8_103_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_104 ext33_8_104_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_105 ext33_8_105_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_106 ext33_8_106_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_107 ext33_8_107_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_108 ext33_8_108_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_109 ext33_8_109_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_110 ext33_8_110_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_111 ext33_8_111_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_112 ext33_8_112_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_113 ext33_8_113_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_114 ext33_8_114_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_115 ext33_8_115_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_116 ext33_8_116_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_117 ext33_8_117_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_118 ext33_8_118_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_119 ext33_8_119_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_120 ext33_8_120_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_121 ext33_8_121_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_122 ext33_8_122_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_123 ext33_8_123_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_124 ext33_8_124_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_125 ext33_8_125_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_126 ext33_8_126_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_127 ext33_8_127_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_128 ext33_8_128_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_129 ext33_8_129_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_130 ext33_8_130_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_131 ext33_8_131_ok mask hpg⟩
  · simp only [good33P_8_3, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_132 ext33_8_132_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_133 ext33_8_133_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_134 ext33_8_134_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_135 ext33_8_135_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_136 ext33_8_136_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_137 ext33_8_137_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_138 ext33_8_138_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_139 ext33_8_139_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_140 ext33_8_140_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_141 ext33_8_141_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_142 ext33_8_142_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_143 ext33_8_143_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_144 ext33_8_144_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_145 ext33_8_145_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_146 ext33_8_146_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_147 ext33_8_147_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_148 ext33_8_148_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_149 ext33_8_149_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_150 ext33_8_150_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_151 ext33_8_151_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_152 ext33_8_152_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_153 ext33_8_153_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_154 ext33_8_154_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_155 ext33_8_155_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_156 ext33_8_156_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_157 ext33_8_157_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_158 ext33_8_158_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_159 ext33_8_159_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_160 ext33_8_160_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_161 ext33_8_161_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_162 ext33_8_162_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_163 ext33_8_163_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_164 ext33_8_164_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_165 ext33_8_165_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_166 ext33_8_166_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_167 ext33_8_167_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_168 ext33_8_168_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_169 ext33_8_169_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_170 ext33_8_170_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_171 ext33_8_171_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_172 ext33_8_172_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_173 ext33_8_173_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_174 ext33_8_174_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_175 ext33_8_175_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_176 ext33_8_176_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_177 ext33_8_177_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_178 ext33_8_178_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_179 ext33_8_179_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_180 ext33_8_180_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_181 ext33_8_181_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_182 ext33_8_182_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_183 ext33_8_183_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_184 ext33_8_184_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_185 ext33_8_185_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_186 ext33_8_186_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_187 ext33_8_187_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_188 ext33_8_188_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_189 ext33_8_189_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_190 ext33_8_190_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_191 ext33_8_191_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_192 ext33_8_192_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_193 ext33_8_193_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_194 ext33_8_194_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_195 ext33_8_195_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_196 ext33_8_196_ok mask hpg⟩
    · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_9_sound ext33_8_197 ext33_8_197_ok mask hpg⟩

theorem pathGood33_complete_10 : ∀ T : Tournament 10, PathGood 3 3 T → ∃ g ∈ good33P_10, TourneyIso T (codeToTourney 10 g) := by
  refine pathGood_step pathGood33_complete_9 fun g hg => ?_
  simp only [good33P_9, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_0 ext33_9_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_1 ext33_9_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_2 ext33_9_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_3 ext33_9_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_4 ext33_9_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_5 ext33_9_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_6 ext33_9_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_7 ext33_9_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_8 ext33_9_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_9 ext33_9_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_10 ext33_9_10_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_11 ext33_9_11_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_12 ext33_9_12_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_13 ext33_9_13_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_14 ext33_9_14_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_15 ext33_9_15_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_16 ext33_9_16_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_17 ext33_9_17_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_18 ext33_9_18_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_19 ext33_9_19_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_20 ext33_9_20_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_21 ext33_9_21_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_22 ext33_9_22_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_23 ext33_9_23_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_24 ext33_9_24_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_25 ext33_9_25_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_26 ext33_9_26_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_27 ext33_9_27_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_28 ext33_9_28_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_29 ext33_9_29_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_30 ext33_9_30_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_31 ext33_9_31_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_32 ext33_9_32_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_33 ext33_9_33_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_34 ext33_9_34_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_35 ext33_9_35_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_36 ext33_9_36_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_37 ext33_9_37_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_38 ext33_9_38_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_39 ext33_9_39_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_40 ext33_9_40_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_41 ext33_9_41_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_42 ext33_9_42_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_43 ext33_9_43_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_44 ext33_9_44_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_45 ext33_9_45_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_46 ext33_9_46_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_47 ext33_9_47_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_48 ext33_9_48_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_49 ext33_9_49_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_50 ext33_9_50_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_51 ext33_9_51_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_52 ext33_9_52_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_53 ext33_9_53_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_54 ext33_9_54_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_55 ext33_9_55_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_56 ext33_9_56_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_57 ext33_9_57_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_58 ext33_9_58_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_59 ext33_9_59_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_60 ext33_9_60_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_61 ext33_9_61_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_62 ext33_9_62_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_63 ext33_9_63_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_64 ext33_9_64_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_65 ext33_9_65_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_66 ext33_9_66_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_67 ext33_9_67_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_68 ext33_9_68_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_69 ext33_9_69_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_70 ext33_9_70_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_71 ext33_9_71_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_72 ext33_9_72_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_73 ext33_9_73_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_74 ext33_9_74_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_75 ext33_9_75_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_76 ext33_9_76_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_77 ext33_9_77_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_78 ext33_9_78_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_79 ext33_9_79_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_80 ext33_9_80_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_81 ext33_9_81_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_82 ext33_9_82_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_83 ext33_9_83_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_84 ext33_9_84_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_85 ext33_9_85_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_86 ext33_9_86_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_87 ext33_9_87_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_88 ext33_9_88_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_89 ext33_9_89_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_90 ext33_9_90_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_91 ext33_9_91_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_92 ext33_9_92_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_93 ext33_9_93_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_94 ext33_9_94_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_95 ext33_9_95_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_96 ext33_9_96_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_97 ext33_9_97_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_98 ext33_9_98_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_99 ext33_9_99_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_100 ext33_9_100_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_101 ext33_9_101_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_102 ext33_9_102_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_103 ext33_9_103_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_104 ext33_9_104_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_105 ext33_9_105_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_106 ext33_9_106_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_107 ext33_9_107_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_108 ext33_9_108_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_109 ext33_9_109_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_110 ext33_9_110_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_111 ext33_9_111_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_112 ext33_9_112_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_113 ext33_9_113_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_114 ext33_9_114_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_115 ext33_9_115_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_116 ext33_9_116_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_117 ext33_9_117_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_118 ext33_9_118_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_119 ext33_9_119_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_120 ext33_9_120_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_121 ext33_9_121_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_122 ext33_9_122_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_123 ext33_9_123_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_124 ext33_9_124_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs33PTrie_sound good33PTrie_10_sound ext33_9_125 ext33_9_125_ok mask hpg⟩

/-- **Unconditional Upper Bound `t_path(3, 3) ≤ 9`** (pure Lean 4 kernel, zero external SAT hypotheses!). -/
theorem not_existsAvoidingPath_10_3_3 : ¬ ExistsAvoidingPath 10 3 3 := by
  rintro ⟨T, C, c, hc⟩
  rcases pathGood33_complete_10 T ⟨C, c, hc⟩ with ⟨g, hg, _⟩
  simp [good33P_10] at hg

/-- **Unconditional Exact Threshold Theorem `t_walk(3, 3) = t_path(3, 3) = 9`** (pure Lean 4 kernel,
settling Girão et al., Combinatorica 44 (2024), Conjectures 1.7 and 5.3 for `(3, 3)` with ZERO external certificates!). -/
theorem t_3_3_exact_unconditional :
    IsExactWalkThreshold 3 3 9 ∧ IsExactPathThreshold 3 3 9 ∧
      t_walk 3 3 = 9 ∧ t_path 3 3 = 9 :=
  exact_both_of_walk_lower_path_upper lower_bound_3_3.1 not_existsAvoidingPath_10_3_3

theorem good33W_1_grid : ∀ g ∈ good33W_1, HasGridEmbedding (codeToTourney 1 g) 3 2 := by
  intro g hg; simp only [good33W_1, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0]]) rfl

theorem good33W_2_grid : ∀ g ∈ good33W_2, HasGridEmbedding (codeToTourney 2 g) 3 2 := by
  intro g hg; simp only [good33W_2, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [0,0]]) rfl

theorem good33W_3_grid : ∀ g ∈ good33W_3, HasGridEmbedding (codeToTourney 3 g) 3 2 := by
  intro g hg; simp only [good33W_3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [1,0], [0,2]]) rfl

theorem good33W_4_grid : ∀ g ∈ good33W_4, HasGridEmbedding (codeToTourney 4 g) 3 2 := by
  intro g hg; simp only [good33W_4, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [1,0], [0,2], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [0,2], [2,0], [1,0]]) rfl

theorem good33W_5_grid : ∀ g ∈ good33W_5, HasGridEmbedding (codeToTourney 5 g) 3 2 := by
  intro g hg; simp only [good33W_5, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [2,0], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1], [0,2], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [1,1], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [0,2], [1,0], [2,0], [0,1]]) rfl

theorem good33W_6_grid : ∀ g ∈ good33W_6, HasGridEmbedding (codeToTourney 6 g) 3 2 := by
  intro g hg; simp only [good33W_6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [1,1], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [1,1], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,0], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [1,2], [2,0], [0,1], [1,0], [0,2]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [1,2], [0,1], [0,2], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [1,2], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl

theorem good33W_7_grid : ∀ g ∈ good33W_7, HasGridEmbedding (codeToTourney 7 g) 3 2 := by
  intro g hg; simp only [good33W_7, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,0], [1,2], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [1,1], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [1,2], [2,0], [0,1], [1,0], [0,2], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [1,2], [0,1], [0,2], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [0,2], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1], [1,2], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [1,1], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [1,0], [2,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [1,0], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [1,0], [2,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl

theorem good33W_8_a_grid : ∀ g ∈ good33W_8_a, HasGridEmbedding (codeToTourney 8 g) 3 2 := by
  intro g hg; simp only [good33W_8_a, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [1,0], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [1,0], [2,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [2,1], [1,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [2,1], [1,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [1,0], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [0,2], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [1,1], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [0,1], [2,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [1,0], [2,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [1,0], [2,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,1], [0,2], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0]]) rfl

theorem good33W_8_b_grid : ∀ g ∈ good33W_8_b, HasGridEmbedding (codeToTourney 8 g) 3 2 := by
  intro g hg; simp only [good33W_8_b, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [1,0], [2,0], [0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [2,1], [1,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [0,2], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,0], [2,1], [1,1], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [1,0], [2,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,2], [1,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [2,0], [1,1], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl

theorem good33W_8_ab_grid : ∀ g ∈ good33W_8_a ++ good33W_8_b, HasGridEmbedding (codeToTourney 8 g) 3 2 := by
  intro g hg; rcases List.mem_append.1 hg with ha | hb
  · exact good33W_8_a_grid g ha
  · exact good33W_8_b_grid g hb

theorem good33W_9_grid : ∀ g ∈ good33W_9, HasGridEmbedding (codeToTourney 9 g) 3 2 := by
  intro g hg; simp only [good33W_9, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [2,1], [1,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [1,1], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [2,1], [1,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [0,1], [2,0], [1,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [0,2], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [2,0], [1,1], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [1,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [0,2], [1,1], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [2,1], [1,2], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [0,1], [2,0], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [1,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,0], [2,1], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [0,2], [2,1], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [0,2], [2,1], [1,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [1,0], [2,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [1,0], [0,1], [2,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,2], [0,1], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [1,0], [2,0], [0,2], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [2,0], [1,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [0,2], [1,1], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [2,0], [1,1], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [1,1], [2,1], [2,0], [0,1], [0,2], [1,0], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[2,2], [1,2], [2,1], [1,1], [0,2], [1,0], [2,0], [0,1], [0,0]]) rfl

theorem walkGood33_complete_1 : ∀ T : Tournament 1, WalkGood 3 3 T → ∃ g ∈ good33W_1, TourneyIso T (codeToTourney 1 g) :=
  fun T hT => pathGood33_complete_1 T (walkGood_implies_pathGood hT)

theorem walkGood33_complete_2 : ∀ T : Tournament 2, WalkGood 3 3 T → ∃ g ∈ good33W_2, TourneyIso T (codeToTourney 2 g) :=
  fun T hT => pathGood33_complete_2 T (walkGood_implies_pathGood hT)

theorem walkGood33_complete_3 : ∀ T : Tournament 3, WalkGood 3 3 T → ∃ g ∈ good33W_3, TourneyIso T (codeToTourney 3 g) :=
  fun T hT => pathGood33_complete_3 T (walkGood_implies_pathGood hT)

theorem walkGood33_complete_4 : ∀ T : Tournament 4, WalkGood 3 3 T → ∃ g ∈ good33W_4, TourneyIso T (codeToTourney 4 g) :=
  fun T hT => pathGood33_complete_4 T (walkGood_implies_pathGood hT)

theorem walkGood33_complete_5 : ∀ T : Tournament 5, WalkGood 3 3 T → ∃ g ∈ good33W_5, TourneyIso T (codeToTourney 5 g) :=
  fun T hT => pathGood33_complete_5 T (walkGood_implies_pathGood hT)

theorem walkGood33_mem_of_pathGood_6 : ∀ g ∈ good33P_6, WalkGood 3 3 (codeToTourney 6 g) → g ∈ good33W_6 := by
  intro g hg hwg
  simp only [good33P_6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg bad33w_0
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg bad33w_1
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem walkGood33_complete_6 : ∀ T : Tournament 6, WalkGood 3 3 T → ∃ g ∈ good33W_6, TourneyIso T (codeToTourney 6 g) := by
  intro T hT
  rcases pathGood33_complete_6 T (walkGood_implies_pathGood hT) with ⟨g, hg, hiso⟩
  exact ⟨g, walkGood33_mem_of_pathGood_6 g hg (walkGood_of_iso hiso hT), hiso⟩

theorem walkGood33_mem_of_pathGood_7 : ∀ g ∈ good33P_7, WalkGood 3 3 (codeToTourney 7 g) → g ∈ good33W_7 := by
  intro g hg hwg
  simp only [good33P_7, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5]) bad33w_0 (by decide) rfl rfl)
  · decide
  · exact absurd hwg bad33w_2
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6]) bad33w_0 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5]) bad33w_1 (by decide) rfl rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6]) bad33w_1 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,4,1,2,3,5]) bad33w_0 (by decide) rfl rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem walkGood33_complete_7 : ∀ T : Tournament 7, WalkGood 3 3 T → ∃ g ∈ good33W_7, TourneyIso T (codeToTourney 7 g) := by
  intro T hT
  rcases pathGood33_complete_7 T (walkGood_implies_pathGood hT) with ⟨g, hg, hiso⟩
  exact ⟨g, walkGood33_mem_of_pathGood_7 g hg (walkGood_of_iso hiso hT), hiso⟩

theorem walkGood33_mem_of_pathGood_8 : ∀ g ∈ good33P_8, WalkGood 3 3 (codeToTourney 8 g) → g ∈ good33W_8_a ++ good33W_8_b := by
  intro g hg hwg
  rw [good33P_8_split] at hg
  rcases list_mem_of_split3 hg with hg | hg | hg
  · simp only [good33P_8_1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact absurd hwg bad33w_3
    · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5]) bad33w_0 (by decide) rfl rfl)
    · exact List.mem_append_right _ (by decide)
    · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5,6]) bad33w_2 (by decide) rfl rfl)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6]) bad33w_0 (by decide) rfl rfl)
    · exact absurd hwg bad33w_4
    · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6,7]) bad33w_2 (by decide) rfl rfl)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
  · simp only [good33P_8_2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6]) bad33w_1 (by decide) rfl rfl)
    · exact absurd hwg (walkGood_not_of_embed (verts := [0,4,1,2,3,5]) bad33w_0 (by decide) rfl rfl)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
  · simp only [good33P_8_3, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact absurd hwg bad33w_5
    · exact List.mem_append_left _ (by decide)
    · exact absurd hwg bad33w_6
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact absurd hwg bad33w_7
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact absurd hwg (walkGood_not_of_embed (verts := [2,3,4,5,6,7]) bad33w_1 (by decide) rfl rfl)
    · exact absurd hwg (walkGood_not_of_embed (verts := [1,5,2,3,4,6]) bad33w_0 (by decide) rfl rfl)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_right _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)
    · exact List.mem_append_left _ (by decide)

theorem walkGood33_complete_8 : ∀ T : Tournament 8, WalkGood 3 3 T → ∃ g ∈ good33W_8_a ++ good33W_8_b, TourneyIso T (codeToTourney 8 g) := by
  intro T hT
  rcases pathGood33_complete_8 T (walkGood_implies_pathGood hT) with ⟨g, hg, hiso⟩
  exact ⟨g, walkGood33_mem_of_pathGood_8 g hg (walkGood_of_iso hiso hT), hiso⟩

theorem walkGood33_mem_of_pathGood_9 : ∀ g ∈ good33P_9, WalkGood 3 3 (codeToTourney 9 g) → g ∈ good33W_9 := by
  intro g hg hwg
  simp only [good33P_9, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact absurd hwg bad33w_8
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg bad33w_9
  · decide
  · decide
  · decide
  · exact absurd hwg bad33w_10
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6,7,8]) bad33w_3 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6]) bad33w_0 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5,6,7]) bad33w_4 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6,7]) bad33w_2 (by decide) rfl rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg bad33w_11
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5,6,7]) bad33w_5 (by decide) rfl rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,5,6,7]) bad33w_7 (by decide) rfl rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg (walkGood_not_of_embed (verts := [2,3,4,5,6,7]) bad33w_1 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,5,2,3,4,6]) bad33w_0 (by decide) rfl rfl)
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hwg bad33w_12
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,6,7,8]) bad33w_5 (by decide) rfl rfl)
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6,7,8]) bad33w_5 (by decide) rfl rfl)
  · exact absurd hwg bad33w_13
  · exact absurd hwg (walkGood_not_of_embed (verts := [1,2,3,4,5,6,7,8]) bad33w_6 (by decide) rfl rfl)
  · exact absurd hwg bad33w_14
  · exact absurd hwg (walkGood_not_of_embed (verts := [0,1,2,3,4,6,7,8]) bad33w_5 (by decide) rfl rfl)

theorem walkGood33_complete_9 : ∀ T : Tournament 9, WalkGood 3 3 T → ∃ g ∈ good33W_9, TourneyIso T (codeToTourney 9 g) := by
  intro T hT
  rcases pathGood33_complete_9 T (walkGood_implies_pathGood hT) with ⟨g, hg, hiso⟩
  exact ⟨g, walkGood33_mem_of_pathGood_9 g hg (walkGood_of_iso hiso hT), hiso⟩

/-- Every `(3, 3)`-walk-good tournament embeds into the grid `[3]^2`. -/
theorem hasGridEmbedding_of_walkGood_3_3 {n : ℕ} (T : Tournament n) (h : WalkGood 3 3 T) :
    HasGridEmbedding T 3 2 := by
  have hn9 : n ≤ 9 := by
    by_contra hgt
    exact not_existsAvoidingPath_10_3_3
      (existsAvoidingPath_of_le (by omega) ⟨T, walkGood_implies_pathGood h⟩)
  match n, T, h with
  | 0, _, _ => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | 1, T, h =>
    rcases walkGood33_complete_1 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_1_grid g hg)
  | 2, T, h =>
    rcases walkGood33_complete_2 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_2_grid g hg)
  | 3, T, h =>
    rcases walkGood33_complete_3 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_3_grid g hg)
  | 4, T, h =>
    rcases walkGood33_complete_4 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_4_grid g hg)
  | 5, T, h =>
    rcases walkGood33_complete_5 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_5_grid g hg)
  | 6, T, h =>
    rcases walkGood33_complete_6 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_6_grid g hg)
  | 7, T, h =>
    rcases walkGood33_complete_7 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_7_grid g hg)
  | 8, T, h =>
    rcases walkGood33_complete_8 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_8_ab_grid g hg)
  | 9, T, h =>
    rcases walkGood33_complete_9 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good33W_9_grid g hg)
  | n + 10, _, _ => omega

/-- **Exact `(3, 3)` Grid Classification (Walks):** for EVERY `n` and EVERY tournament `T`,
`T` is `(3, 3)`-walk-good if and only if `T` embeds into `[3]^2`. -/
theorem walkGood_iff_gridEmbedding_3_3 {n : ℕ} (T : Tournament n) :
    WalkGood 3 3 T ↔ HasGridEmbedding T 3 2 :=
  ⟨hasGridEmbedding_of_walkGood_3_3 T,
   fun h => gridEmbedding_avoidsWalk (by omega : 1 ≤ 3) h⟩

/-- **Colour Reduction holds unconditionally at `(3, 3)`.** -/
theorem colorReduction_3_3 : ColorReductionHolds 3 3 := by
  intro n T hwg
  exact gridEmbedding_avoidsWalk_fin (by omega : 1 ≤ 2) ((walkGood_iff_gridEmbedding_3_3 T).1 hwg)

theorem no_walkGood_3_3_of_ge_10 {n : ℕ} (hn : 10 ≤ n) (T : Tournament n) :
    ¬ WalkGood 3 3 T :=
  fun h => not_existsAvoidingPath_10_3_3 (existsAvoidingPath_of_le hn ⟨T, walkGood_implies_pathGood h⟩)

theorem no_pathGood_3_3_of_ge_10 {n : ℕ} (hn : 10 ≤ n) (T : Tournament n) :
    ¬ PathGood 3 3 T :=
  fun h => not_existsAvoidingPath_10_3_3 (existsAvoidingPath_of_le hn ⟨T, h⟩)

theorem good33W_1_pairwise_noIso : checkPairwiseNoIsoOmlogm 1 good33W_1 = true := rfl
theorem card_walkGood_classes_3_3_1 :
    Nonempty (Fin 1 ≃ { q : TourneyClass 1 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 1 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 1 := by
  simpa [good33W_1] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_1
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_1_grid c hc))
    walkGood33_complete_1
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_1_pairwise_noIso)

theorem good33W_2_pairwise_noIso : checkPairwiseNoIsoOmlogm 2 good33W_2 = true := rfl
theorem card_walkGood_classes_3_3_2 :
    Nonempty (Fin 1 ≃ { q : TourneyClass 2 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 2 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 1 := by
  simpa [good33W_2] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_2
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_2_grid c hc))
    walkGood33_complete_2
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_2_pairwise_noIso)

theorem good33W_3_pairwise_noIso : checkPairwiseNoIsoOmlogm 3 good33W_3 = true := rfl
theorem card_walkGood_classes_3_3_3 :
    Nonempty (Fin 2 ≃ { q : TourneyClass 3 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 3 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 2 := by
  simpa [good33W_3] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_3
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_3_grid c hc))
    walkGood33_complete_3
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_3_pairwise_noIso)

theorem good33W_4_pairwise_noIso : checkPairwiseNoIsoOmlogm 4 good33W_4 = true := rfl
theorem card_walkGood_classes_3_3_4 :
    Nonempty (Fin 4 ≃ { q : TourneyClass 4 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 4 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 4 := by
  simpa [good33W_4] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_4
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_4_grid c hc))
    walkGood33_complete_4
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_4_pairwise_noIso)

theorem good33W_5_pairwise_noIso : checkPairwiseNoIsoOmlogm 5 good33W_5 = true := rfl
theorem card_walkGood_classes_3_3_5 :
    Nonempty (Fin 11 ≃ { q : TourneyClass 5 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 5 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 11 := by
  simpa [good33W_5] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_5
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_5_grid c hc))
    walkGood33_complete_5
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_5_pairwise_noIso)

theorem good33W_6_pairwise_noIso : checkPairwiseNoIsoOmlogm 6 good33W_6 = true := rfl
theorem card_walkGood_classes_3_3_6 :
    Nonempty (Fin 39 ≃ { q : TourneyClass 6 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 6 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 39 := by
  simpa [good33W_6] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_6
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_6_grid c hc))
    walkGood33_complete_6
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_6_pairwise_noIso)

theorem good33W_7_pairwise_noIso : checkPairwiseNoIsoOmlogm 7 good33W_7 = true := rfl
theorem card_walkGood_classes_3_3_7 :
    Nonempty (Fin 116 ≃ { q : TourneyClass 7 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 7 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 116 := by
  simpa [good33W_7] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_7
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_7_grid c hc))
    walkGood33_complete_7
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_7_pairwise_noIso)

theorem good33W_8_a_pairwise_noIso : checkPairwiseNoIsoOmlogm 8 good33W_8_a = true := rfl
theorem good33W_8_b_pairwise_noIso : checkPairwiseNoIsoOmlogm 8 good33W_8_b = true := rfl
theorem good33W_8_a_lt_pivot : good33W_8_a.all (fun c => listNatLt (wlKey 8 c) pivot33W_8) = true := by
  have h1 : (good33W_8_a.take 32).all (fun c => listNatLt (wlKey 8 c) pivot33W_8) = true := rfl
  have h2 : ((good33W_8_a.drop 32).take 32).all (fun c => listNatLt (wlKey 8 c) pivot33W_8) = true := rfl
  have h3 : ((good33W_8_a.drop 32).drop 32).all (fun c => listNatLt (wlKey 8 c) pivot33W_8) = true := rfl
  rw [← List.take_append_drop 32 good33W_8_a, List.all_append, h1, Bool.true_and,
      ← List.take_append_drop 32 (good33W_8_a.drop 32), List.all_append, h2, h3, Bool.and_self]

theorem good33W_8_b_ge_pivot : good33W_8_b.all (fun c => listNatLe pivot33W_8 (wlKey 8 c)) = true := by
  have h1 : (good33W_8_b.take 32).all (fun c => listNatLe pivot33W_8 (wlKey 8 c)) = true := rfl
  have h2 : ((good33W_8_b.drop 32).take 32).all (fun c => listNatLe pivot33W_8 (wlKey 8 c)) = true := rfl
  have h3 : ((good33W_8_b.drop 32).drop 32).all (fun c => listNatLe pivot33W_8 (wlKey 8 c)) = true := rfl
  rw [← List.take_append_drop 32 good33W_8_b, List.all_append, h1, Bool.true_and,
      ← List.take_append_drop 32 (good33W_8_b.drop 32), List.all_append, h2, h3, Bool.and_self]
theorem good33W_8_ab_len : (good33W_8_a ++ good33W_8_b).length = 185 := by
  rw [List.length_append]
  have ha : good33W_8_a.length = 93 := rfl
  have hb : good33W_8_b.length = 92 := rfl
  omega
theorem card_walkGood_classes_3_3_8 :
    Nonempty (Fin 185 ≃ { q : TourneyClass 8 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 8 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 185 := by
  have h := card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h)
    (good33W_8_a ++ good33W_8_b)
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_8_ab_grid c hc))
    walkGood33_complete_8
    (pairwise_append_of_pivot good33W_8_a_pairwise_noIso good33W_8_b_pairwise_noIso
      good33W_8_a_lt_pivot good33W_8_b_ge_pivot)
  rw [good33W_8_ab_len] at h
  exact h

theorem good33W_9_pairwise_noIso : checkPairwiseNoIsoOmlogm 9 good33W_9 = true := rfl
theorem card_walkGood_classes_3_3_9 :
    Nonempty (Fin 107 ≃ { q : TourneyClass 9 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 9 // ClassPred (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) q } = 107 := by
  simpa [good33W_9] using card_classes_eq_of_complete_reps (WalkGood 3 3) (fun h => walkGood_iff_of_iso h) good33W_9
    (fun c hc => (walkGood_iff_gridEmbedding_3_3 _).2 (good33W_9_grid c hc))
    walkGood33_complete_9
    (pairwise_not_tourneyIso_of_checkOmlogm good33W_9_pairwise_noIso)

end TournamentEdgeColor.MaxLean
