/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.Obs24
public import TournamentEdgeColor.NonIsoCheck
public import TournamentEdgeColor.Ext24_1
public import TournamentEdgeColor.Ext24_2
public import TournamentEdgeColor.Ext24_3
public import TournamentEdgeColor.Ext24_4
public import TournamentEdgeColor.Ext24_5
public import TournamentEdgeColor.Ext24_6
import Mathlib.Tactic

@[expose] public section
namespace TournamentEdgeColor.MaxLean

open TournamentEdgeColor

theorem pathGood24_complete_1 : ∀ T : Tournament 1, PathGood 2 4 T → ∃ g ∈ good24_1, TourneyIso T (codeToTourney 1 g) :=
  fun T _ => ⟨0, by simp [good24_1], tourney_one_iso T⟩

theorem pathGood24_complete_2 : ∀ T : Tournament 2, PathGood 2 4 T → ∃ g ∈ good24_2, TourneyIso T (codeToTourney 2 g) := by
  refine pathGood_step pathGood24_complete_1 fun g hg => ?_
  simp only [good24_1, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_2_sound ext24_1_0 ext24_1_0_ok mask hpg⟩

theorem pathGood24_complete_3 : ∀ T : Tournament 3, PathGood 2 4 T → ∃ g ∈ good24_3, TourneyIso T (codeToTourney 3 g) := by
  refine pathGood_step pathGood24_complete_2 fun g hg => ?_
  simp only [good24_2, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_3_sound ext24_2_0 ext24_2_0_ok mask hpg⟩

theorem pathGood24_complete_4 : ∀ T : Tournament 4, PathGood 2 4 T → ∃ g ∈ good24_4, TourneyIso T (codeToTourney 4 g) := by
  refine pathGood_step pathGood24_complete_3 fun g hg => ?_
  simp only [good24_3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_4_sound ext24_3_0 ext24_3_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_4_sound ext24_3_1 ext24_3_1_ok mask hpg⟩

theorem pathGood24_complete_5 : ∀ T : Tournament 5, PathGood 2 4 T → ∃ g ∈ good24_5, TourneyIso T (codeToTourney 5 g) := by
  refine pathGood_step pathGood24_complete_4 fun g hg => ?_
  simp only [good24_4, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_5_sound ext24_4_0 ext24_4_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_5_sound ext24_4_1 ext24_4_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_5_sound ext24_4_2 ext24_4_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_5_sound ext24_4_3 ext24_4_3_ok mask hpg⟩

theorem pathGood24_complete_6 : ∀ T : Tournament 6, PathGood 2 4 T → ∃ g ∈ good24_6, TourneyIso T (codeToTourney 6 g) := by
  refine pathGood_step pathGood24_complete_5 fun g hg => ?_
  simp only [good24_5, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_0 ext24_5_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_1 ext24_5_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_2 ext24_5_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_3 ext24_5_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_4 ext24_5_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_5 ext24_5_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_6 ext24_5_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_7 ext24_5_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_8 ext24_5_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_9 ext24_5_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_6_sound ext24_5_10 ext24_5_10_ok mask hpg⟩

theorem pathGood24_complete_7 : ∀ T : Tournament 7, PathGood 2 4 T → ∃ g ∈ good24_7, TourneyIso T (codeToTourney 7 g) := by
  refine pathGood_step pathGood24_complete_6 fun g hg => ?_
  simp only [good24_6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_0 ext24_6_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_1 ext24_6_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_2 ext24_6_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_3 ext24_6_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_4 ext24_6_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_5 ext24_6_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_6 ext24_6_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_7 ext24_6_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_8 ext24_6_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_9 ext24_6_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_10 ext24_6_10_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_11 ext24_6_11_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_12 ext24_6_12_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_13 ext24_6_13_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_14 ext24_6_14_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_15 ext24_6_15_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_16 ext24_6_16_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_17 ext24_6_17_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_18 ext24_6_18_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_19 ext24_6_19_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_20 ext24_6_20_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_21 ext24_6_21_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_22 ext24_6_22_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_23 ext24_6_23_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_24 ext24_6_24_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_25 ext24_6_25_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_26 ext24_6_26_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_27 ext24_6_27_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_28 ext24_6_28_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_29 ext24_6_29_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_30 ext24_6_30_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_31 ext24_6_31_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_32 ext24_6_32_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_33 ext24_6_33_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_34 ext24_6_34_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_35 ext24_6_35_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_36 ext24_6_36_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_37 ext24_6_37_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_38 ext24_6_38_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_39 ext24_6_39_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_40 ext24_6_40_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_41 ext24_6_41_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_7_sound ext24_6_42 ext24_6_42_ok mask hpg⟩

theorem pathGood24_complete_8 : ∀ T : Tournament 8, PathGood 2 4 T → ∃ g ∈ good24_8, TourneyIso T (codeToTourney 8 g) := by
  refine pathGood_step pathGood24_complete_7 fun g hg => ?_
  simp only [good24_7, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_0 ext24_7_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_1 ext24_7_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_2 ext24_7_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_3 ext24_7_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_4 ext24_7_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_5 ext24_7_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_6 ext24_7_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_7 ext24_7_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_8 ext24_7_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_9 ext24_7_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_10 ext24_7_10_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_11 ext24_7_11_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_12 ext24_7_12_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_13 ext24_7_13_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_14 ext24_7_14_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_15 ext24_7_15_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_16 ext24_7_16_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_17 ext24_7_17_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_18 ext24_7_18_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_19 ext24_7_19_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_20 ext24_7_20_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_21 ext24_7_21_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_22 ext24_7_22_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_23 ext24_7_23_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_24 ext24_7_24_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_25 ext24_7_25_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_26 ext24_7_26_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_27 ext24_7_27_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_28 ext24_7_28_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_29 ext24_7_29_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_30 ext24_7_30_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_31 ext24_7_31_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_32 ext24_7_32_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_33 ext24_7_33_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_34 ext24_7_34_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_35 ext24_7_35_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_36 ext24_7_36_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_37 ext24_7_37_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_38 ext24_7_38_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_39 ext24_7_39_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_40 ext24_7_40_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_41 ext24_7_41_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_42 ext24_7_42_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_43 ext24_7_43_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_44 ext24_7_44_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_45 ext24_7_45_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_46 ext24_7_46_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_47 ext24_7_47_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_48 ext24_7_48_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_49 ext24_7_49_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_50 ext24_7_50_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_51 ext24_7_51_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_52 ext24_7_52_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_53 ext24_7_53_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_54 ext24_7_54_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_55 ext24_7_55_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_56 ext24_7_56_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_57 ext24_7_57_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_58 ext24_7_58_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_59 ext24_7_59_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_60 ext24_7_60_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_61 ext24_7_61_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_62 ext24_7_62_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_63 ext24_7_63_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_64 ext24_7_64_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_65 ext24_7_65_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_66 ext24_7_66_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_67 ext24_7_67_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_68 ext24_7_68_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_69 ext24_7_69_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_70 ext24_7_70_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_71 ext24_7_71_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_72 ext24_7_72_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_73 ext24_7_73_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_8_sound ext24_7_74 ext24_7_74_ok mask hpg⟩

theorem pathGood24_complete_9 : ∀ T : Tournament 9, PathGood 2 4 T → ∃ g ∈ good24_9, TourneyIso T (codeToTourney 9 g) := by
  refine pathGood_step pathGood24_complete_8 fun g hg => ?_
  simp only [good24_8, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_0 ext24_8_0_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_1 ext24_8_1_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_2 ext24_8_2_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_3 ext24_8_3_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_4 ext24_8_4_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_5 ext24_8_5_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_6 ext24_8_6_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_7 ext24_8_7_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_8 ext24_8_8_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_9 ext24_8_9_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_10 ext24_8_10_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_11 ext24_8_11_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_12 ext24_8_12_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_13 ext24_8_13_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_14 ext24_8_14_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_15 ext24_8_15_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_16 ext24_8_16_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_17 ext24_8_17_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_18 ext24_8_18_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_19 ext24_8_19_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_20 ext24_8_20_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_21 ext24_8_21_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_22 ext24_8_22_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_23 ext24_8_23_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_24 ext24_8_24_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_25 ext24_8_25_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_26 ext24_8_26_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_27 ext24_8_27_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_28 ext24_8_28_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_29 ext24_8_29_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_30 ext24_8_30_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_31 ext24_8_31_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_32 ext24_8_32_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_33 ext24_8_33_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_34 ext24_8_34_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_35 ext24_8_35_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_36 ext24_8_36_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_37 ext24_8_37_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_38 ext24_8_38_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_39 ext24_8_39_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_40 ext24_8_40_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_41 ext24_8_41_ok mask hpg⟩
  · exact ⟨by decide, fun mask hpg => extCert_sound (by decide) obs24Trie_sound good24Trie_9_sound ext24_8_42 ext24_8_42_ok mask hpg⟩

/-- **Unconditional Upper Bound `t_path(2, 4) ≤ 8`** (pure Lean 4 kernel, zero external SAT hypotheses!). -/
theorem not_existsAvoidingPath_9_2_4 : ¬ ExistsAvoidingPath 9 2 4 := by
  rintro ⟨T, C, c, hc⟩
  rcases pathGood24_complete_9 T ⟨C, c, hc⟩ with ⟨g, hg, _⟩
  simp [good24_9] at hg

/-- **Unconditional Exact Threshold Theorem `t_walk(2, 4) = t_path(2, 4) = 8`** (pure Lean 4 kernel,
settling Girão et al., Combinatorica 44 (2024), Conjectures 1.7 and 5.3 for `(2, 4)` with ZERO external certificates!). -/
theorem t_2_4_exact_unconditional :
    IsExactWalkThreshold 2 4 8 ∧ IsExactPathThreshold 2 4 8 ∧
      t_walk 2 4 = 8 ∧ t_path 2 4 = 8 :=
  exact_both_of_walk_lower_path_upper lower_bound_2_4.1 not_existsAvoidingPath_9_2_4

theorem good24_1_grid : ∀ g ∈ good24_1, HasGridEmbedding (codeToTourney 1 g) 2 3 := by
  intro g hg; simp only [good24_1, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,0]]) rfl

theorem good24_2_grid : ∀ g ∈ good24_2, HasGridEmbedding (codeToTourney 2 g) 2 3 := by
  intro g hg; simp only [good24_2, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,0,0]]) rfl

theorem good24_3_grid : ∀ g ∈ good24_3, HasGridEmbedding (codeToTourney 3 g) 2 3 := by
  intro g hg; simp only [good24_3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,0], [1,0,0]]) rfl

theorem good24_4_grid : ∀ g ∈ good24_4, HasGridEmbedding (codeToTourney 4 g) 2 3 := by
  intro g hg; simp only [good24_4, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,1], [0,1,0], [1,0,0]]) rfl

theorem good24_5_grid : ∀ g ∈ good24_5, HasGridEmbedding (codeToTourney 5 g) 2 3 := by
  intro g hg; simp only [good24_5, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,0], [1,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [0,1,0], [1,0,1], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,1], [1,1,0], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,0], [1,0,1], [0,0,1], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,0,0], [0,0,1]]) rfl

theorem good24_6_grid : ∀ g ∈ good24_6, HasGridEmbedding (codeToTourney 6 g) 2 3 := by
  intro g hg; simp only [good24_6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [1,1,0], [0,1,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [0,1,0], [1,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [0,1,0], [1,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,1,0], [1,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,0,1], [0,1,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,0], [1,0,1], [0,0,1], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [0,0,1], [1,1,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [0,1,0], [1,1,0], [0,0,1]]) rfl

theorem good24_7_grid : ∀ g ∈ good24_7, HasGridEmbedding (codeToTourney 7 g) 2 3 := by
  intro g hg; simp only [good24_7, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,1,0], [1,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,1,0], [1,0,1], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,1,0], [1,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [0,0,1], [1,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [0,0,1], [1,1,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,1,0], [1,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [0,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [0,0,1], [1,1,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[0,1,1], [1,0,1], [1,0,0], [0,1,0], [1,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [1,0,0], [0,1,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [0,1,0], [1,1,0], [0,0,1]]) rfl

theorem good24_8_grid : ∀ g ∈ good24_8, HasGridEmbedding (codeToTourney 8 g) 2 3 := by
  intro g hg; simp only [good24_8, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,1,0], [1,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,1,0], [1,0,1], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,1,0], [1,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [0,0,1], [1,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [0,0,1], [1,1,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [0,0,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [1,0,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [0,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [0,1,0], [1,1,0], [1,0,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [0,1,0], [0,0,1], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [1,0,0], [0,1,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,1,0], [0,0,1], [0,1,0], [1,0,0], [0,0,0]]) rfl
  · exact hasGridEmbedding_of_checkGridEmb (coords := [[1,1,1], [0,1,1], [1,0,1], [1,0,0], [0,1,0], [1,1,0], [0,0,1], [0,0,0]]) rfl

/-- Every `(2, 4)`-path-good tournament embeds into the grid `[2]^3`. -/
theorem hasGridEmbedding_of_pathGood_2_4 {n : ℕ} (T : Tournament n) (h : PathGood 2 4 T) :
    HasGridEmbedding T 2 3 := by
  have hn8 : n ≤ 8 := by
    by_contra hgt
    exact not_existsAvoidingPath_9_2_4 (existsAvoidingPath_of_le (by omega) ⟨T, h⟩)
  match n, T, h with
  | 0, _, _ => exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | 1, T, h =>
    rcases pathGood24_complete_1 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_1_grid g hg)
  | 2, T, h =>
    rcases pathGood24_complete_2 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_2_grid g hg)
  | 3, T, h =>
    rcases pathGood24_complete_3 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_3_grid g hg)
  | 4, T, h =>
    rcases pathGood24_complete_4 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_4_grid g hg)
  | 5, T, h =>
    rcases pathGood24_complete_5 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_5_grid g hg)
  | 6, T, h =>
    rcases pathGood24_complete_6 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_6_grid g hg)
  | 7, T, h =>
    rcases pathGood24_complete_7 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_7_grid g hg)
  | 8, T, h =>
    rcases pathGood24_complete_8 T h with ⟨g, hg, hiso⟩
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (good24_8_grid g hg)
  | n + 9, _, _ => omega

/-- **Exact `(2, 4)` Grid Classification (Walks):** for EVERY `n` and EVERY tournament `T`,
`T` is `(2, 4)`-walk-good if and only if `T` embeds into `[2]^3`. -/
theorem walkGood_iff_gridEmbedding_2_4 {n : ℕ} (T : Tournament n) :
    WalkGood 2 4 T ↔ HasGridEmbedding T 2 3 :=
  ⟨fun h => hasGridEmbedding_of_pathGood_2_4 T (walkGood_implies_pathGood h),
   fun h => gridEmbedding_avoidsWalk (by omega : 1 ≤ 2) h⟩

/-- **Exact `(2, 4)` Grid Classification (Paths):** for EVERY `n` and EVERY tournament `T`,
`T` is `(2, 4)`-path-good if and only if `T` embeds into `[2]^3`. -/
theorem pathGood_iff_gridEmbedding_2_4 {n : ℕ} (T : Tournament n) :
    PathGood 2 4 T ↔ HasGridEmbedding T 2 3 :=
  ⟨hasGridEmbedding_of_pathGood_2_4 T,
   fun h => walkGood_implies_pathGood (gridEmbedding_avoidsWalk (by omega : 1 ≤ 2) h)⟩

/-- **Colour Reduction holds unconditionally at `(2, 4)`.** -/
theorem colorReduction_2_4 : ColorReductionHolds 2 4 := by
  intro n T hwg
  exact gridEmbedding_avoidsWalk_fin (by omega : 1 ≤ 3) ((walkGood_iff_gridEmbedding_2_4 T).1 hwg)

theorem good24_1_pairwise_noIso : checkPairwiseNoIsoOmlogm 1 good24_1 = true := rfl
theorem card_walkGood_classes_2_4_1 :
    Nonempty (Fin 1 ≃ { q : TourneyClass 1 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 1 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 1 := by
  simpa [good24_1] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_1
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_1_grid c hc))
    (fun T hT => pathGood24_complete_1 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_1_pairwise_noIso)

theorem good24_2_pairwise_noIso : checkPairwiseNoIsoOmlogm 2 good24_2 = true := rfl
theorem card_walkGood_classes_2_4_2 :
    Nonempty (Fin 1 ≃ { q : TourneyClass 2 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 2 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 1 := by
  simpa [good24_2] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_2
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_2_grid c hc))
    (fun T hT => pathGood24_complete_2 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_2_pairwise_noIso)

theorem good24_3_pairwise_noIso : checkPairwiseNoIsoOmlogm 3 good24_3 = true := rfl
theorem card_walkGood_classes_2_4_3 :
    Nonempty (Fin 2 ≃ { q : TourneyClass 3 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 3 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 2 := by
  simpa [good24_3] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_3
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_3_grid c hc))
    (fun T hT => pathGood24_complete_3 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_3_pairwise_noIso)

theorem good24_4_pairwise_noIso : checkPairwiseNoIsoOmlogm 4 good24_4 = true := rfl
theorem card_walkGood_classes_2_4_4 :
    Nonempty (Fin 4 ≃ { q : TourneyClass 4 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 4 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 4 := by
  simpa [good24_4] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_4
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_4_grid c hc))
    (fun T hT => pathGood24_complete_4 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_4_pairwise_noIso)

theorem good24_5_pairwise_noIso : checkPairwiseNoIsoOmlogm 5 good24_5 = true := rfl
theorem card_walkGood_classes_2_4_5 :
    Nonempty (Fin 11 ≃ { q : TourneyClass 5 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 5 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 11 := by
  simpa [good24_5] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_5
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_5_grid c hc))
    (fun T hT => pathGood24_complete_5 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_5_pairwise_noIso)

theorem good24_6_pairwise_noIso : checkPairwiseNoIsoOmlogm 6 good24_6 = true := rfl
theorem card_walkGood_classes_2_4_6 :
    Nonempty (Fin 43 ≃ { q : TourneyClass 6 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 6 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 43 := by
  simpa [good24_6] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_6
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_6_grid c hc))
    (fun T hT => pathGood24_complete_6 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_6_pairwise_noIso)

theorem good24_7_pairwise_noIso : checkPairwiseNoIsoOmlogm 7 good24_7 = true := rfl
theorem card_walkGood_classes_2_4_7 :
    Nonempty (Fin 75 ≃ { q : TourneyClass 7 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 7 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 75 := by
  simpa [good24_7] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_7
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_7_grid c hc))
    (fun T hT => pathGood24_complete_7 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_7_pairwise_noIso)

theorem good24_8_pairwise_noIso : checkPairwiseNoIsoOmlogm 8 good24_8 = true := rfl
theorem card_walkGood_classes_2_4_8 :
    Nonempty (Fin 43 ≃ { q : TourneyClass 8 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass 8 // ClassPred (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) q } = 43 := by
  simpa [good24_8] using card_classes_eq_of_complete_reps (WalkGood 2 4) (fun h => walkGood_iff_of_iso h) good24_8
    (fun c hc => (walkGood_iff_gridEmbedding_2_4 _).2 (good24_8_grid c hc))
    (fun T hT => pathGood24_complete_8 T (walkGood_implies_pathGood hT))
    (pairwise_not_tourneyIso_of_checkOmlogm good24_8_pairwise_noIso)

theorem no_walkGood_2_4_of_ge_9 {n : ℕ} (hn : 9 ≤ n) (T : Tournament n) :
    ¬ WalkGood 2 4 T :=
  fun h => not_existsAvoidingPath_9_2_4 (existsAvoidingPath_of_le hn ⟨T, walkGood_implies_pathGood h⟩)

theorem no_pathGood_2_4_of_ge_9 {n : ℕ} (hn : 9 ≤ n) (T : Tournament n) :
    ¬ PathGood 2 4 T :=
  fun h => not_existsAvoidingPath_9_2_4 (existsAvoidingPath_of_le hn ⟨T, h⟩)

end TournamentEdgeColor.MaxLean
