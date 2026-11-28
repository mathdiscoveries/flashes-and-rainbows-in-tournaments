/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.MaxLeanCore
import Mathlib.Tactic

@[expose] public section
namespace TournamentEdgeColor.MaxLean

open TournamentEdgeColor

section FastWLNonIso

/-- Sum of `16 ^ (col u)` over out-neighbours `u` of `v`, traversing a precomputed colour list. -/
def sumWithCol (code v : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | u, c :: cs => (if bitEdge code v u then 16 ^ c else 0) + sumWithCol code v (u + 1) cs

theorem sumWithCol_eq (code v : ℕ) (f : ℕ → ℕ) :
    ∀ (base : ℕ) (col : List ℕ),
      (∀ (i : ℕ) (hi : i < col.length), col[i] = f (base + i)) →
      sumWithCol code v base col =
        ∑ i : Fin col.length,
          if bitEdge code v (base + i.val) then 16 ^ (f (base + i.val)) else 0 := by
  intro base col
  induction col generalizing base with
  | nil =>
    intro _
    simp [sumWithCol]
  | cons c cs ih =>
    intro hcol
    unfold sumWithCol
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    congr 1
    · have h0 := hcol 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      simp [h0]
    · rw [ih (base + 1)]
      · apply Finset.sum_congr rfl
        intro i _
        have hadd : base + (i.val + 1) = base + 1 + i.val := by omega
        simp [hadd]
      · intro i hi
        have hi' := hcol (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hi'
        rw [hi']
        congr 1
        omega

/-- Compute the WL signature list from a precomputed vertex-colour list in `O(n^2)`. -/
def wlSigsFromColGo (code pow16n : ℕ) (allCol : List ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | v, cv :: rest =>
    (cv * pow16n + sumWithCol code v 0 allCol) ::
      wlSigsFromColGo code pow16n allCol (v + 1) rest

def wlSigsFromCol (n code : ℕ) (col : List ℕ) : List ℕ :=
  wlSigsFromColGo code (16 ^ n) col 0 col

theorem wlSigsFromColGo_length (code pow16n : ℕ) (allCol : List ℕ) :
    ∀ (base : ℕ) (L : List ℕ), (wlSigsFromColGo code pow16n allCol base L).length = L.length := by
  intro base L
  induction L generalizing base with
  | nil => rfl
  | cons _ rest ih => simp [wlSigsFromColGo, ih]

theorem wlSigsFromColGo_getElem (code pow16n : ℕ) (allCol : List ℕ) :
    ∀ (base : ℕ) (L : List ℕ) (i : ℕ) (hi : i < L.length),
      (wlSigsFromColGo code pow16n allCol base L)[i]'(by rw [wlSigsFromColGo_length]; exact hi) =
        L[i] * pow16n + sumWithCol code (base + i) 0 allCol := by
  intro base L
  induction L generalizing base with
  | nil => intro i hi; simp at hi
  | cons cv rest ih =>
    intro i hi
    cases i with
    | zero => simp [wlSigsFromColGo]
    | succ i' =>
      simp only [wlSigsFromColGo, List.getElem_cons_succ]
      rw [ih (base + 1) i' (by simp at hi; omega)]
      have hadd : base + 1 + i' = base + (i' + 1) := by omega
      simp [hadd]

theorem wlSigsFromCol_length (n code : ℕ) (col : List ℕ) :
    (wlSigsFromCol n code col).length = col.length :=
  wlSigsFromColGo_length code (16 ^ n) col 0 col

theorem wlSigsFromCol_getElem {n code r : ℕ} {col : List ℕ}
    (hlen : col.length = n)
    (hcol : ∀ (i : ℕ) (hi : i < n),
      col[i]'(by omega) = wlColorT (codeToTourney n code) r ⟨i, hi⟩)
    (i : ℕ) (hi : i < n) :
    (wlSigsFromCol n code col)[i]'(by rw [wlSigsFromCol_length, hlen]; exact hi) =
      wlSigT (codeToTourney n code) (wlColorT (codeToTourney n code) r) ⟨i, hi⟩ := by
  have hgo : (wlSigsFromCol n code col)[i]'(by rw [wlSigsFromCol_length, hlen]; exact hi) =
      col[i]'(by omega) * (16 ^ n) + sumWithCol code (0 + i) 0 col :=
    wlSigsFromColGo_getElem code (16 ^ n) col 0 col i (by omega)
  rw [hgo]
  simp only [Nat.zero_add]
  unfold wlSigT
  rw [hcol i hi]
  congr 1
  let f : ℕ → ℕ := fun u =>
    if hu : u < n then wlColorT (codeToTourney n code) r ⟨u, hu⟩ else 0
  rw [sumWithCol_eq code i f 0 col (fun j hj => by
    have hjn : j < n := by omega
    simp only [Nat.zero_add, f, hjn, ↓reduceDIte]
    exact hcol j hjn)]
  refine Finset.sum_bij (fun (j : Fin col.length) _ => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro b _
    exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    have hjn : j.val < n := by omega
    simp only [Nat.zero_add, f, hjn, ↓reduceDIte]
    rfl

/-- Count elements strictly less than `x` in a list. -/
def countLtList (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if Nat.blt y x then 1 else 0) + countLtList x ys

theorem countLtList_eq (x : ℕ) :
    ∀ (L : List ℕ),
      countLtList x L = (Finset.univ.filter (fun i : Fin L.length => L[i.val] < x)).card := by
  intro L
  induction L with
  | nil => simp [countLtList]
  | cons y ys ih =>
    unfold countLtList
    rw [ih, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    congr 1
    by_cases h : y < x
    · simp [(nat_blt_eq_true y x).2 h, h]
    · simp [(nat_blt_eq_false y x).2 (by omega), h]

/-- One list-cached WL refinement round in `O(n^2)`. -/
def wlStepList (n code : ℕ) (col : List ℕ) : List ℕ :=
  let sigs := wlSigsFromCol n code col
  sigs.map (fun s => countLtList s sigs)

/-- `r`-round list-cached WL vertex colour vector in `O(r * n^2)`. -/
def wlColList (n code : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | r + 1 => wlStepList n code (wlColList n code r)

theorem wlColList_length (n code : ℕ) : ∀ r, (wlColList n code r).length = n := by
  intro r
  induction r with
  | zero => simp [wlColList]
  | succ r ih => simp [wlColList, wlStepList, wlSigsFromCol_length, ih]

theorem wlColList_getElem (n code : ℕ) :
    ∀ (r i : ℕ) (hi : i < n),
      (wlColList n code r)[i]'(by rw [wlColList_length]; exact hi) =
        wlColorT (codeToTourney n code) r ⟨i, hi⟩ := by
  intro r
  induction r with
  | zero =>
    intro i hi
    simp [wlColList, wlColorT]
  | succ r ih =>
    intro i hi
    simp only [wlColList, wlStepList, List.getElem_map]
    rw [wlSigsFromCol_getElem (wlColList_length n code r) (fun j hj => ih j hj) i hi]
    rw [countLtList_eq]
    unfold wlColorT wlStepT
    have hlen : (wlSigsFromCol n code (wlColList n code r)).length = n := by
      rw [wlSigsFromCol_length, wlColList_length]
    refine Finset.card_bij
      (fun (j : Fin (wlSigsFromCol n code (wlColList n code r)).length) _ =>
        (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjn : j.val < n := by omega
      have hget := wlSigsFromCol_getElem (wlColList_length n code r) (fun k hk => ih k hk) j.val hjn
      rwa [← hget]
    · intro a _ b _ hab
      exact Fin.ext (Fin.mk.inj hab)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := wlSigsFromCol_getElem (wlColList_length n code r) (fun k hk => ih k hk) b.val b.isLt
      rwa [hget]

/-- Insertion sort on `List ℕ` for canonicalising short (`n ≤ 9`) signature lists. -/
def natInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: natInsert x ys

def natSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => natInsert x (natSort xs)

theorem nat_ble_eq_true (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

theorem nat_ble_eq_false (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, nat_ble_eq_true]
  omega

theorem natInsert_perm (x : ℕ) : ∀ L : List ℕ, (natInsert x L).Perm (x :: L) := by
  intro L
  induction L with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold natInsert
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem natSort_perm : ∀ L : List ℕ, (natSort L).Perm L := by
  intro L
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (natInsert_perm x _).trans (List.Perm.cons x ih)

theorem natInsert_sorted (x : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → (natInsert x L).Pairwise (· ≤ ·) := by
  intro L
  induction L with
  | nil => intro _; simp [natInsert]
  | cons y ys ih =>
    intro h
    rw [List.pairwise_cons] at h
    unfold natInsert
    cases hle : Nat.ble x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih h.2⟩
      have hmem := (natInsert_perm x ys).subset hz
      rcases List.mem_cons.1 hmem with rfl | hys
      · have hgt : y < z := (nat_ble_eq_false z y).1 hle
        omega
      · exact h.1 z hys
    · simp only [↓reduceIte]
      have hxy : x ≤ y := (nat_ble_eq_true x y).1 hle
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hz with rfl | hys
      · exact hxy
      · exact hxy.trans (h.1 z hys)

theorem natSort_sorted : ∀ L : List ℕ, (natSort L).Pairwise (· ≤ ·) := by
  intro L
  induction L with
  | nil => simp [natSort]
  | cons x xs ih => exact natInsert_sorted x ih

theorem natSort_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) : natSort L₁ = natSort L₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (natSort_sorted L₁) (natSort_sorted L₂)
    ((natSort_perm L₁).trans (h.trans (natSort_perm L₂).symm))

theorem list_count_eq_card_filter (x : ℕ) :
    ∀ (L : List ℕ),
      L.count x = (Finset.univ.filter (fun i : Fin L.length => L[i.val] = x)).card := by
  intro L
  induction L with
  | nil => simp
  | cons y ys ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases h : y = x
    · subst h; simp [Nat.add_comm]
    · simp [beq_false_of_ne h, h]

/-- Canonical sorted 3-round WL signature key of a tournament code in `O(n^2)`. -/
def wlKey (n code : ℕ) : List ℕ :=
  natSort (wlSigsFromCol n code (wlColList n code 3))

theorem wlKey_eq_of_iso {n code1 code2 : ℕ}
    (h : TourneyIso (codeToTourney n code1) (codeToTourney n code2)) :
    wlKey n code1 = wlKey n code2 := by
  rcases h with ⟨e, he⟩
  have hcol := wlColorT_iso e he 3
  have hsig : ∀ v : Fin n,
      wlSigT (codeToTourney n code1) (wlColorT (codeToTourney n code1) 3) (e v) =
      wlSigT (codeToTourney n code2) (wlColorT (codeToTourney n code2) 3) v := by
    intro v
    unfold wlSigT
    rw [hcol v]
    congr 1
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro u _
    rw [hcol u]
    have hiff := he v u
    by_cases hv : (codeToTourney n code2).edge v u
    · simp [hv, hiff.2 hv]
    · simp [hv, mt hiff.1 hv]
  unfold wlKey
  apply natSort_eq_of_perm
  rw [List.perm_iff_count]
  intro x
  set S1 := wlSigsFromCol n code1 (wlColList n code1 3)
  set S2 := wlSigsFromCol n code2 (wlColList n code2 3)
  have hlen1 : S1.length = n := by rw [wlSigsFromCol_length, wlColList_length]
  have hlen2 : S2.length = n := by rw [wlSigsFromCol_length, wlColList_length]
  rw [list_count_eq_card_filter x S1, list_count_eq_card_filter x S2]
  refine Finset.card_bij
    (fun (i : Fin S1.length) _ => (⟨(e.symm ⟨i.val, by omega⟩).val, by omega⟩ : Fin S2.length))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h1 := wlSigsFromCol_getElem (wlColList_length n code1 3)
      (fun j hj => wlColList_getElem n code1 3 j hj) i.val (by omega)
    have h2 := wlSigsFromCol_getElem (wlColList_length n code2 3)
      (fun j hj => wlColList_getElem n code2 3 j hj)
      (e.symm ⟨i.val, by omega⟩).val (e.symm ⟨i.val, by omega⟩).isLt
    change S1[i.val] = x at hi
    change S2[(e.symm ⟨i.val, by omega⟩).val]'(by omega) = x
    rw [h2, ← hsig (e.symm ⟨i.val, by omega⟩), e.apply_symm_apply, ← h1]
    exact hi
  · intro a _ b _ hab
    have hval : (e.symm ⟨a.val, by omega⟩).val = (e.symm ⟨b.val, by omega⟩).val :=
      Fin.mk.inj hab
    have heq := e.symm.injective (Fin.ext hval)
    exact Fin.ext (Fin.mk.inj heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨(e ⟨j.val, by omega⟩).val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := wlSigsFromCol_getElem (wlColList_length n code1 3)
        (fun k hk => wlColList_getElem n code1 3 k hk)
        (e ⟨j.val, by omega⟩).val (e ⟨j.val, by omega⟩).isLt
      have h2 := wlSigsFromCol_getElem (wlColList_length n code2 3)
        (fun k hk => wlColList_getElem n code2 3 k hk) j.val (by omega)
      change S1[(e ⟨j.val, by omega⟩).val]'(by omega) = x
      change S2[j.val] = x at hj
      rw [h1, hsig ⟨j.val, by omega⟩, ← h2]
      exact hj
    · apply Fin.ext
      show (e.symm ⟨(e ⟨j.val, by omega⟩).val, _⟩).val = j.val
      have : (⟨(e ⟨j.val, by omega⟩).val, (e ⟨j.val, by omega⟩).isLt⟩ : Fin n) = e ⟨j.val, by omega⟩ := rfl
      rw [this, e.symm_apply_apply]

/-- Safe 0-default list lookup for precomputed colour lists. -/
def listGet0 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGet0 xs k

theorem listGet0_eq_getElem : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length),
    listGet0 L i = L[i] := by
  intro L
  induction L with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by simp at hi; omega)

/-- Check `recFn v = true` for every `v` matching `targetCol` and `checkPrevEdges`,
without mutual recursion or `let rec`. -/
def allMatchingVerts (code1 code2 idx : ℕ) (pref : List ℕ) (targetCol : ℕ)
    (recFn : ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | v, cv :: rest =>
    (if Nat.beq cv targetCol && checkPrevEdges code1 code2 idx v 0 pref then recFn v else true) &&
    allMatchingVerts code1 code2 idx pref targetCol recFn (v + 1) rest

theorem allMatchingVerts_sound (code1 code2 idx : ℕ) (pref : List ℕ) (targetCol : ℕ)
    (recFn : ℕ → Bool) :
    ∀ (base : ℕ) (L : List ℕ),
      allMatchingVerts code1 code2 idx pref targetCol recFn base L = true →
      ∀ (i : ℕ) (hi : i < L.length),
        L[i] = targetCol →
        checkPrevEdges code1 code2 idx (base + i) 0 pref = true →
        recFn (base + i) = true := by
  intro base L
  induction L generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons cv rest ih =>
    intro h i hi hcol hprev
    unfold allMatchingVerts at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hcol
      simp only [Nat.add_zero] at hprev ⊢
      have h1 := h.1
      simp only [(nat_beq_eq_true cv targetCol).2 hcol, hprev, Bool.and_self, ↓reduceIte] at h1
      exact h1
    | succ i' =>
      simp only [List.getElem_cons_succ] at hcol
      have hadd : base + (i' + 1) = base + 1 + i' := by omega
      rw [hadd] at hprev ⊢
      exact ih (base + 1) h.2 i' (by simp at hi; omega) hcol hprev

/-- Fast list-cached colour-preserving backtracking non-isomorphism checker. -/
def noIsoLoopL (n code1 code2 : ℕ) (c1 c2 : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, idx, pref =>
    if Nat.beq idx n then false
    else
      allMatchingVerts code1 code2 idx pref (listGet0 c2 idx)
        (fun v => noIsoLoopL n code1 code2 c1 c2 fuel (idx + 1) (pref ++ [v])) 0 c1

theorem noIsoLoopL_sound {n code1 code2 : ℕ}
    (e : Fin n ≃ Fin n)
    (he : ∀ u v, (codeToTourney n code1).edge (e u) (e v) ↔ (codeToTourney n code2).edge u v) :
    ∀ (fuel idx : ℕ) (pref : List ℕ),
      idx ≤ n →
      pref.length = idx →
      (∀ (k : ℕ) (hk : k < pref.length), ∃ hlt : k < n, pref[k] = (e ⟨k, hlt⟩).val) →
      noIsoLoopL n code1 code2 (wlColList n code1 3) (wlColList n code2 3) fuel idx pref = true →
      False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; unfold noIsoLoopL at h; cases h
  | succ fuel ih =>
    intro idx pref hidx hlen hpref hchk
    unfold noIsoLoopL at hchk
    by_cases hdone : idx = n
    · simp [(nat_beq_eq_true idx n).2 hdone] at hchk
    · simp only [(nat_beq_eq_false idx n).2 hdone, Bool.false_eq_true, ↓reduceIte] at hchk
      have hidx_lt : idx < n := by omega
      let idxF : Fin n := ⟨idx, hidx_lt⟩
      let vF : Fin n := e idxF
      have hc1_len : (wlColList n code1 3).length = n := wlColList_length n code1 3
      have hc2_len : (wlColList n code2 3).length = n := wlColList_length n code2 3
      have hcol_eq :
          (wlColList n code1 3)[vF.val]'(by omega) = listGet0 (wlColList n code2 3) idx := by
        rw [listGet0_eq_getElem (wlColList n code2 3) idx (by omega)]
        rw [wlColList_getElem n code1 3 vF.val vF.isLt,
            wlColList_getElem n code2 3 idx hidx_lt]
        exact wlColorT_iso e he 3 idxF
      have hprev_ok : checkPrevEdges code1 code2 idx (0 + vF.val) 0 pref = true := by
        simpa using checkPrevEdges_of_iso e he idxF 0 pref (by simpa using hpref)
          (fun k hk => by show 0 + k < idx; omega)
      have hv_ok := allMatchingVerts_sound code1 code2 idx pref (listGet0 (wlColList n code2 3) idx)
        (fun v => noIsoLoopL n code1 code2 (wlColList n code1 3) (wlColList n code2 3)
          fuel (idx + 1) (pref ++ [v]))
        0 (wlColList n code1 3) hchk vF.val (by omega) hcol_eq hprev_ok
      simp only [Nat.zero_add] at hv_ok
      apply ih (idx + 1) (pref ++ [vF.val]) (by omega) (by simp [hlen]) _ hv_ok
      intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hklt : k < pref.length
      · rcases hpref k hklt with ⟨hlt, hget⟩
        exact ⟨hlt, by rw [List.getElem_append_left hklt]; exact hget⟩
      · have hkeq : k = idx := by omega
        subst hkeq
        refine ⟨hidx_lt, ?_⟩
        rw [List.getElem_append_right (by omega)]
        simp [hlen, vF, idxF]

def noIsoPairL (n code1 code2 : ℕ) : Bool :=
  noIsoLoopL n code1 code2 (wlColList n code1 3) (wlColList n code2 3) (n + 1) 0 []

theorem noIsoPairL_sound {n code1 code2 : ℕ} (h : noIsoPairL n code1 code2 = true) :
    ¬ TourneyIso (codeToTourney n code1) (codeToTourney n code2) := by
  rintro ⟨e, he⟩
  exact noIsoLoopL_sound e he (n + 1) 0 [] (Nat.zero_le n) rfl (fun k hk => by simp at hk) h

/-- Strict lexicographic order on `List ℕ`. -/
def listNatLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if Nat.blt a b then true
    else if Nat.beq a b then listNatLt as bs
    else false

def listNatLe (a b : List ℕ) : Bool := !(listNatLt b a)

theorem listNatLt_irrefl : ∀ a : List ℕ, listNatLt a a = false := by
  intro a
  induction a with
  | nil => rfl
  | cons x xs ih =>
    unfold listNatLt
    simp [(nat_blt_eq_false x x).2 (Nat.lt_irrefl x), ih]

theorem listNatLt_trans :
    ∀ {a b c : List ℕ}, listNatLt a b = true → listNatLt b c = true → listNatLt a c = true := by
  intro a
  induction a with
  | nil =>
    intro b c hab hbc
    cases b with
    | nil => cases hab
    | cons y ys =>
      cases c with
      | nil => cases hbc
      | cons z zs => rfl
  | cons x xs ih =>
    intro b c hab hbc
    cases b with
    | nil => cases hab
    | cons y ys =>
      cases c with
      | nil => cases hbc
      | cons z zs =>
        unfold listNatLt at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · simp [(nat_blt_eq_true x z).2 (by omega)]
          · by_cases hyze : y = z
            · subst hyze; simp [(nat_blt_eq_true x y).2 hxy]
            · simp [(nat_blt_eq_false y z).2 (by omega), (nat_beq_eq_false y z).2 hyze] at hbc
        · by_cases hxye : x = y
          · subst hxye
            simp only [(nat_blt_eq_false x x).2 (Nat.lt_irrefl x), Bool.false_eq_true, ↓reduceIte,
              (nat_beq_eq_true x x).2 rfl] at hab
            by_cases hxz : x < z
            · simp [(nat_blt_eq_true x z).2 hxz]
            · by_cases hxze : x = z
              · subst hxze
                simp only [(nat_blt_eq_false x x).2 (Nat.lt_irrefl x), Bool.false_eq_true, ↓reduceIte,
                  (nat_beq_eq_true x x).2 rfl] at hbc ⊢
                exact ih hab hbc
              · simp [(nat_blt_eq_false x z).2 (by omega), (nat_beq_eq_false x z).2 hxze] at hbc
          · simp [(nat_blt_eq_false x y).2 (by omega), (nat_beq_eq_false x y).2 hxye] at hab

theorem listNatLt_trichotomy :
    ∀ a b : List ℕ, listNatLt a b = true ∨ a = b ∨ listNatLt b a = true := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
    intro b
    cases b with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · left; unfold listNatLt; simp [(nat_blt_eq_true x y).2 hlt]
      · rcases ih ys with h1 | rfl | h2
        · left; unfold listNatLt
          simp [(nat_blt_eq_false x x).2 (Nat.lt_irrefl x), h1]
        · exact Or.inr (Or.inl rfl)
        · right; right; unfold listNatLt
          simp [(nat_blt_eq_false x x).2 (Nat.lt_irrefl x), h2]
      · right; right; unfold listNatLt; simp [(nat_blt_eq_true y x).2 hgt]

theorem listNatLt_of_lt_le {a b c : List ℕ}
    (hab : listNatLt a b = true) (hbc : listNatLe b c = true) : listNatLt a c = true := by
  unfold listNatLe at hbc
  simp only [Bool.not_eq_true'] at hbc
  rcases listNatLt_trichotomy b c with hlt | rfl | hgt
  · exact listNatLt_trans hab hlt
  · exact hab
  · rw [hgt] at hbc; cases hbc

theorem listNatLe_trans {a b c : List ℕ}
    (hab : listNatLe a b = true) (hbc : listNatLe b c = true) : listNatLe a c = true := by
  unfold listNatLe at hab hbc ⊢
  simp only [Bool.not_eq_true'] at hab hbc ⊢
  rcases listNatLt_trichotomy c a with hca | rfl | hac
  · exfalso
    have hcb : listNatLt c b = true := listNatLt_of_lt_le hca (by unfold listNatLe; simp [hab])
    rw [hcb] at hbc; cases hbc
  · exact listNatLt_irrefl c
  · cases h : listNatLt c a
    · rfl
    · exfalso
      have hlt := listNatLt_trans hac h
      rw [listNatLt_irrefl] at hlt; cases hlt

/-- Verify keys in a sorted `(key, code)` list are non-decreasing. -/
def checkKeysLeFrom (k : List ℕ) : List (List ℕ × ℕ) → Bool
  | [] => true
  | (k', _) :: rest => listNatLe k k' && checkKeysLeFrom k' rest

def checkKeysLe : List (List ℕ × ℕ) → Bool
  | [] => true
  | (k, _) :: rest => checkKeysLeFrom k rest

theorem checkKeysLeFrom_mem :
    ∀ {k : List ℕ} {S : List (List ℕ × ℕ)},
      checkKeysLeFrom k S = true →
      ∀ p ∈ S, listNatLe k p.1 = true := by
  intro k S
  induction S generalizing k with
  | nil => intro _ p hp; cases hp
  | cons a rest ih =>
    intro h p hp
    unfold checkKeysLeFrom at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hmem
    · exact h.1
    · exact listNatLe_trans h.1 (ih h.2 p hmem)

/-- Check `(k, c)` is non-isomorphic to every subsequent element in a key-sorted list:
stops at the VERY FIRST strictly larger key `k < k'`! -/
def checkBlockAgainst (n : ℕ) (k : List ℕ) (c : ℕ) : List (List ℕ × ℕ) → Bool
  | [] => true
  | (k', c') :: rest =>
    if listNatLt k k' then true
    else if listNatLt k' k then false
    else noIsoPairL n c c' && checkBlockAgainst n k c rest

def checkSortedNonIso (n : ℕ) : List (List ℕ × ℕ) → Bool
  | [] => true
  | (k, c) :: rest => checkBlockAgainst n k c rest && checkSortedNonIso n rest

theorem checkBlockAgainst_sound {n : ℕ} {k : List ℕ} {c : ℕ} (hk : k = wlKey n c) :
    ∀ {S : List (List ℕ × ℕ)},
      (∀ p ∈ S, p.1 = wlKey n p.2) →
      checkKeysLe S = true →
      checkBlockAgainst n k c S = true →
      ∀ p ∈ S, ¬ TourneyIso (codeToTourney n c) (codeToTourney n p.2) := by
  intro S
  induction S with
  | nil => intro _ _ _ p hp; cases hp
  | cons a rest ih =>
    rcases a with ⟨k', c'⟩
    intro hvalid hmono hchk p hp
    unfold checkBlockAgainst at hchk
    cases hlt1 : listNatLt k k'
    · simp only [hlt1, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hlt2 : listNatLt k' k
      · simp only [hlt2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases List.mem_cons.1 hp with rfl | hmem
        · exact noIsoPairL_sound hchk.1
        · have hmono_rest : checkKeysLe rest = true := by
            cases rest with
            | nil => rfl
            | cons b bs =>
              unfold checkKeysLe checkKeysLeFrom at hmono
              rw [Bool.and_eq_true] at hmono
              exact hmono.2
          exact ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq)) hmono_rest hchk.2 p hmem
      · simp only [hlt2, ↓reduceIte] at hchk
        cases hchk
    · -- `k < k'`, and every `p ∈ (k', c') :: rest` has `k' ≤ p.1`, hence `k < p.1`, hence `k ≠ p.1`!
      have hkp : listNatLt k p.1 = true := by
        rcases List.mem_cons.1 hp with rfl | hmem
        · exact hlt1
        · have hle : listNatLe k' p.1 = true := checkKeysLeFrom_mem hmono p hmem
          exact listNatLt_of_lt_le hlt1 hle
      intro hiso
      have heqk : k = p.1 := by
        rw [hk, hvalid p hp]
        exact wlKey_eq_of_iso hiso
      rw [heqk, listNatLt_irrefl] at hkp
      cases hkp

theorem checkSortedNonIso_sound {n : ℕ} :
    ∀ {S : List (List ℕ × ℕ)},
      (∀ p ∈ S, p.1 = wlKey n p.2) →
      checkKeysLe S = true →
      checkSortedNonIso n S = true →
      S.Pairwise (fun a b => ¬ TourneyIso (codeToTourney n a.2) (codeToTourney n b.2)) := by
  intro S
  induction S with
  | nil => intro _ _ _; exact List.Pairwise.nil
  | cons a rest ih =>
    rcases a with ⟨k, c⟩
    intro hvalid hmono hchk
    unfold checkSortedNonIso at hchk
    rw [Bool.and_eq_true] at hchk
    have hmono_rest : checkKeysLe rest = true := by
      cases rest with
      | nil => rfl
      | cons b bs =>
        unfold checkKeysLe checkKeysLeFrom at hmono
        rw [Bool.and_eq_true] at hmono
        exact hmono.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih (fun p hp => hvalid p (List.mem_cons_of_mem _ hp)) hmono_rest hchk.2⟩
    intro p hp
    exact checkBlockAgainst_sound (hvalid (k, c) List.mem_cons_self)
      (fun q hq => hvalid q (List.mem_cons_of_mem _ hq)) hmono_rest hchk.1 p hp

/-- Structurally recursive merge of two sorted lists (zero well-founded recursion!). -/
def structMergeAux {α : Type} (le : α → α → Bool) (a : α) (as : List α)
    (recAs : List α → List α) : List α → List α
  | [] => a :: as
  | b :: bs =>
    if le a b then a :: recAs (b :: bs)
    else b :: structMergeAux le a as recAs bs

def structMerge {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | a :: as, ys => structMergeAux le a as (structMerge le as) ys

theorem structMergeAux_perm {α : Type} (le : α → α → Bool) (a : α) (as : List α)
    (recAs : List α → List α) (hrec : ∀ ys, (recAs ys).Perm (as ++ ys)) :
    ∀ ys, (structMergeAux le a as recAs ys).Perm (a :: (as ++ ys)) := by
  intro ys
  induction ys with
  | nil => simp [structMergeAux]
  | cons b bs ih =>
    unfold structMergeAux
    split
    · exact List.Perm.cons a (hrec (b :: bs))
    · refine (List.Perm.cons b ih).trans ?_
      exact (List.Perm.swap a b (as ++ bs)).trans (List.Perm.cons a List.perm_middle.symm)

theorem structMerge_perm {α : Type} (le : α → α → Bool) :
    ∀ xs ys : List α, (structMerge le xs ys).Perm (xs ++ ys) := by
  intro xs
  induction xs with
  | nil => intro ys; simp [structMerge]
  | cons a as ih => intro ys; exact structMergeAux_perm le a as (structMerge le as) ih ys

def mergePairs {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => structMerge le a b :: mergePairs le rest

theorem mergePairs_perm {α : Type} (le : α → α → Bool) :
    ∀ runs : List (List α), (mergePairs le runs).flatten.Perm runs.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (structMerge_perm le a b).append (mergePairs_perm le rest)

def mergeAll {α : Type} (le : α → α → Bool) : ℕ → List (List α) → List α
  | _, [] => []
  | _, [a] => a
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeAll le fuel (mergePairs le runs)

theorem mergeAll_perm {α : Type} (le : α → α → Bool) :
    ∀ (fuel : ℕ) (runs : List (List α)), (mergeAll le fuel runs).Perm runs.flatten := by
  intro fuel
  induction fuel with
  | zero =>
    intro runs
    cases runs with
    | nil => exact List.Perm.refl _
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons b bs => exact List.Perm.refl _
  | succ fuel ih =>
    intro runs
    cases runs with
    | nil => exact List.Perm.refl _
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAll]
      | cons b bs => exact (ih _).trans (mergePairs_perm le _)

/-- Purely structurally recursive bottom-up merge sort (handles up to `2^10 = 1024` elements). -/
def structMergeSort {α : Type} (le : α → α → Bool) (L : List α) : List α :=
  mergeAll le 10 (L.map (fun x => [x]))

theorem structMergeSort_perm {α : Type} (le : α → α → Bool) (L : List α) :
    (structMergeSort le L).Perm L := by
  have h := mergeAll_perm le 10 (L.map (fun x => [x]))
  have hflat : ∀ M : List α, (M.map (fun x => [x])).flatten = M := by
    intro M
    induction M with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rwa [hflat L] at h

/-- **`O(m log m * n^2)` pure-kernel pairwise non-isomorphism checker** using
list-cached 3-round WL keys, structural bottom-up merge sort, and backtracking only on equal-key collisions. -/
def checkPairwiseNoIsoOmlogm (n : ℕ) (L : List ℕ) : Bool :=
  let S := structMergeSort (fun a b => listNatLe a.1 b.1) (L.map (fun c => (wlKey n c, c)))
  checkKeysLe S && checkSortedNonIso n S

theorem pairwise_not_tourneyIso_of_checkOmlogm {n : ℕ} {L : List ℕ}
    (h : checkPairwiseNoIsoOmlogm n L = true) :
    ∀ (i j : Fin L.length), i ≠ j →
      ¬ TourneyIso (codeToTourney n L[i.val]) (codeToTourney n L[j.val]) := by
  unfold checkPairwiseNoIsoOmlogm at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  set M := L.map (fun c => (wlKey n c, c))
  set S := structMergeSort (fun a b => listNatLe a.1 b.1) M
  have hpermS : S.Perm M := structMergeSort_perm (fun a b => listNatLe a.1 b.1) M
  have hvalid : ∀ p ∈ S, p.1 = wlKey n p.2 := by
    intro p hp
    have hpM := hpermS.subset hp
    rcases List.mem_map.1 hpM with ⟨c, _, rfl⟩
    rfl
  have hpwS : S.Pairwise (fun a b => ¬ TourneyIso (codeToTourney n a.2) (codeToTourney n b.2)) :=
    checkSortedNonIso_sound hvalid h.1 h.2
  have hpwS2 : (S.map Prod.snd).Pairwise (fun a b => ¬ TourneyIso (codeToTourney n a) (codeToTourney n b)) := by
    rw [List.pairwise_map]
    exact hpwS
  have hpermL : (S.map Prod.snd).Perm L := by
    have h1 : (S.map Prod.snd).Perm (M.map Prod.snd) := hpermS.map Prod.snd
    have h2 : M.map Prod.snd = L := by
      simp [M, Function.comp_def]
    rwa [h2] at h1
  have hpwL : L.Pairwise (fun a b => ¬ TourneyIso (codeToTourney n a) (codeToTourney n b)) :=
    (List.Perm.pairwise_iff (fun {a b} hno hiso => hno (tourneyIso_symm hiso)) hpermL).1 hpwS2
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact (List.pairwise_iff_getElem.1 hpwL) i.val j.val i.isLt j.isLt hlt
  · intro hiso
    exact (List.pairwise_iff_getElem.1 hpwL) j.val i.val j.isLt i.isLt hgt (tourneyIso_symm hiso)

end FastWLNonIso

end TournamentEdgeColor.MaxLean
