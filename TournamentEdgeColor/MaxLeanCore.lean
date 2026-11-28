/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.Defs
public import TournamentEdgeColor.GridLowerBound
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic

/-!
# Pure-Kernel Verification Engines for Max-Lean Hardening of `TournamentEdgeColor`

Provides 100% pure-kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only) infrastructure for:
1. Bitmask-encoded tournaments (`codeToTourney n code`), triangular edge indexing (`triIdxU`),
   one-vertex extension decomposition (`extCode`, `tourney_extend_decomp`), and `TourneyIso`
   equivalence classes + exact cardinality counting (`card_classes_eq_of_complete_reps`).
2. Monomorphic Boolean equivalence-relation helpers (`EqRel`, `mkEqRel`) and path/walk avoidance
   bridges (`hm2_of`, `hr4_of`, `hm3_of`, `hr3_of`, `hm3w_of`, `hr3w_of`) enabling fast direct
   pure-kernel LRAT refutation proof terms with zero custom axioms.
3. Compressed decision-tree heredity extension certificates (`CodeTrie`, `ExtCert`, `checkExtCert`)
   with full soundness (`extCert_sound`) lifting `n`-vertex classifications to `n + 1` vertices.
4. Direct grid-embedding certificate verification (`checkGridEmb`, `hasGridEmbedding_of_checkGridEmb`).
5. Zero-sorting base-16 Weisfeiler-Leman 3-round color-refinement isomorphism invariants (`wlColor`,
   `wlDistinct`, `wlDistinct_sound`) plus color-restricted backtracking non-isomorphism certificates
   (`checkNoIso`, `not_tourneyIso_of_checkNoIso`).
-/

@[expose] public section

namespace TournamentEdgeColor.MaxLean

open TournamentEdgeColor

section BitmaskTournaments

/-- Test bit `k` of `code` using kernel-accelerated `Nat.div`/`Nat.mod`/`Nat.pow`. -/
def bitAt (code k : ℕ) : Bool :=
  Nat.beq ((code / (2 ^ k)) % 2) 1

/-- Undirected triangular edge index for distinct vertices `u ≠ v`. -/
def triIdxU (u v : ℕ) : ℕ :=
  if Nat.blt u v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v

/-- Directed edge predicate of the tournament encoded by bitmask `code`.
For `u < v`, bit `triIdx u v` is `1` iff `u → v` (and `0` iff `v → u`). -/
def bitEdge (code u v : ℕ) : Bool :=
  if Nat.blt u v then bitAt code (v * (v - 1) / 2 + u)
  else if Nat.blt v u then !(bitAt code (u * (u - 1) / 2 + v))
  else false

theorem nat_blt_eq_true (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

theorem nat_blt_eq_false (a b : ℕ) : Nat.blt a b = false ↔ ¬ a < b := by
  rw [Bool.eq_false_iff, ne_eq, nat_blt_eq_true]

theorem nat_beq_eq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  simp

theorem nat_beq_eq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, nat_beq_eq_true]

theorem bitAt_eq_true (code k : ℕ) : bitAt code k = true ↔ (code / 2 ^ k) % 2 = 1 := by
  simp [bitAt]

theorem bitAt_eq_false (code k : ℕ) : bitAt code k = false ↔ (code / 2 ^ k) % 2 = 0 := by
  have hlt : (code / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [bitAt, nat_beq_eq_false]
  omega

theorem triIdxU_comm (u v : ℕ) : triIdxU u v = triIdxU v u := by
  unfold triIdxU
  by_cases huv : u < v
  · have h1 : Nat.blt u v = true := (nat_blt_eq_true u v).2 huv
    have h2 : Nat.blt v u = false := (nat_blt_eq_false v u).2 (by omega)
    simp [h1, h2]
  · by_cases hvu : v < u
    · have h1 : Nat.blt u v = false := (nat_blt_eq_false u v).2 huv
      have h2 : Nat.blt v u = true := (nat_blt_eq_true v u).2 hvu
      simp [h1, h2]
    · have heq : u = v := by omega
      subst heq; rfl

theorem triIdxU_eq_triIdx_of_lt {u v : ℕ} (h : u < v) : triIdxU u v = triIdx u v := by
  unfold triIdxU triIdx
  simp [(nat_blt_eq_true u v).2 h]

theorem bitEdge_irrefl (code u : ℕ) : bitEdge code u u = false := by
  unfold bitEdge
  have h : Nat.blt u u = false := (nat_blt_eq_false u u).2 (lt_irrefl u)
  simp [h]

theorem bitEdge_asym (code u v : ℕ) (h : bitEdge code u v = true) :
    bitEdge code v u = false := by
  unfold bitEdge at h ⊢
  by_cases huv : u < v
  · have h1 : Nat.blt u v = true := (nat_blt_eq_true u v).2 huv
    have h2 : Nat.blt v u = false := (nat_blt_eq_false v u).2 (by omega)
    simp only [h1, ↓reduceIte] at h
    simp only [h2, h1, Bool.false_eq_true, ↓reduceIte, h, Bool.not_true]
  · by_cases hvu : v < u
    · have h1 : Nat.blt u v = false := (nat_blt_eq_false u v).2 huv
      have h2 : Nat.blt v u = true := (nat_blt_eq_true v u).2 hvu
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
      simp only [h2, ↓reduceIte, h]
    · have h1 : Nat.blt u v = false := (nat_blt_eq_false u v).2 huv
      have h2 : Nat.blt v u = false := (nat_blt_eq_false v u).2 hvu
      simp [h1, h2] at h

theorem bitEdge_complete (code u v : ℕ) (hne : u ≠ v) :
    bitEdge code u v = true ∨ bitEdge code v u = true := by
  unfold bitEdge
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have h1 : Nat.blt u v = true := (nat_blt_eq_true u v).2 huv
    have h2 : Nat.blt v u = false := (nat_blt_eq_false v u).2 (by omega)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    cases bitAt code (v * (v - 1) / 2 + u) <;> simp
  · have h1 : Nat.blt u v = false := (nat_blt_eq_false u v).2 (by omega)
    have h2 : Nat.blt v u = true := (nat_blt_eq_true v u).2 hvu
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    cases bitAt code (u * (u - 1) / 2 + v) <;> simp

/-- Tournament on `Fin n` decoded from bitmask `code`. -/
def codeToTourney (n code : ℕ) : Tournament n where
  edge u v := bitEdge code u.val v.val = true
  irrefl u h := by rw [bitEdge_irrefl] at h; cases h
  asym u v huv hvu := by rw [bitEdge_asym code u.val v.val huv] at hvu; cases hvu
  complete u v hne := bitEdge_complete code u.val v.val (Fin.val_ne_of_ne hne)

/-- One-vertex extension of an `n`-vertex tournament bitmask `g` by vertex `n`,
where bit `i` of `mask` is `1` iff `i → n` (and `0` iff `n → i`). -/
def extCode (n g mask : ℕ) : ℕ :=
  g + mask * 2 ^ (n * (n - 1) / 2)

theorem bitAt_extCode_lt {n g mask k : ℕ} (hk : k < n * (n - 1) / 2) :
    bitAt (extCode n g mask) k = bitAt g k := by
  unfold bitAt extCode
  set B := n * (n - 1) / 2
  have hpow : 2 ^ B = 2 ^ k * 2 ^ (B - k) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
  have hdiv : (g + mask * 2 ^ B) / 2 ^ k = g / 2 ^ k + mask * 2 ^ (B - k) := by
    have hmul : mask * 2 ^ B = (mask * 2 ^ (B - k)) * 2 ^ k := by rw [hpow]; ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  rw [hdiv]
  have hge1 : 1 ≤ B - k := by omega
  have heven : 2 ∣ 2 ^ (B - k) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge1
    rw [hr, pow_succ]
    exact dvd_mul_left 2 _
  have hmod : (g / 2 ^ k + mask * 2 ^ (B - k)) % 2 = (g / 2 ^ k) % 2 := by
    obtain ⟨q, hq⟩ := heven
    rw [hq]
    have : mask * (2 * q) = 2 * (mask * q) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [hmod]

theorem bitAt_extCode_ge {n g mask i : ℕ} (hg : g < 2 ^ (n * (n - 1) / 2)) :
    bitAt (extCode n g mask) (n * (n - 1) / 2 + i) = bitAt mask i := by
  unfold bitAt extCode
  set B := n * (n - 1) / 2
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv1 : (g + mask * 2 ^ B) / 2 ^ B = mask := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hg, Nat.zero_add]
  rw [hdiv1]

theorem bitEdge_extCode_lt {n g mask u v : ℕ} (hu : u < n) (hv : v < n) :
    bitEdge (extCode n g mask) u v = bitEdge g u v := by
  unfold bitEdge
  by_cases huv : u < v
  · have h1 : Nat.blt u v = true := (nat_blt_eq_true u v).2 huv
    simp only [h1, ↓reduceIte]
    exact bitAt_extCode_lt (triIdx_lt huv hv)
  · by_cases hvu : v < u
    · have h1 : Nat.blt u v = false := (nat_blt_eq_false u v).2 huv
      have h2 : Nat.blt v u = true := (nat_blt_eq_true v u).2 hvu
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      have hlt : u * (u - 1) / 2 + v < n * (n - 1) / 2 := triIdx_lt hvu hu
      rw [bitAt_extCode_lt hlt]
    · have h1 : Nat.blt u v = false := (nat_blt_eq_false u v).2 huv
      have h2 : Nat.blt v u = false := (nat_blt_eq_false v u).2 hvu
      simp [h1, h2]

theorem bitEdge_extCode_right {n g mask u : ℕ} (hg : g < 2 ^ (n * (n - 1) / 2)) (hu : u < n) :
    bitEdge (extCode n g mask) u n = bitAt mask u := by
  unfold bitEdge
  have h1 : Nat.blt u n = true := (nat_blt_eq_true u n).2 hu
  simp only [h1, ↓reduceIte]
  exact bitAt_extCode_ge hg

theorem bitEdge_extCode_left {n g mask v : ℕ} (hg : g < 2 ^ (n * (n - 1) / 2)) (hv : v < n) :
    bitEdge (extCode n g mask) n v = !(bitAt mask v) := by
  unfold bitEdge
  have h1 : Nat.blt n v = false := (nat_blt_eq_false n v).2 (by omega)
  have h2 : Nat.blt v n = true := (nat_blt_eq_true v n).2 hv
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rw [bitAt_extCode_ge hg]

theorem sum_two_pow_fin : ∀ m : ℕ, ∑ i : Fin m, 2 ^ i.val = 2 ^ m - 1 := by
  intro m
  induction m with
  | zero => simp
  | succ r ihr =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ihr]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ, Nat.mul_two]
    omega

/-- Helper: bit `k` of a sum of distinct powers of 2 over `Fin n`. -/
theorem bitAt_sum_fin {n : ℕ} (P : Fin n → Bool) (k : ℕ) (hk : k < n) :
    bitAt (∑ i : Fin n, if P i then 2 ^ i.val else 0) k = P ⟨k, hk⟩ := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set S := ∑ i : Fin m, if P i.castSucc then 2 ^ i.val else 0
    have hSlt : S < 2 ^ m := by
      have hle : S ≤ ∑ i : Fin m, 2 ^ i.val := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      rw [sum_two_pow_fin m] at hle
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    by_cases hkm : k < m
    · have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm)]
      have hge1 : 1 ≤ m - k := by omega
      have heven : 2 ∣ 2 ^ (m - k) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge1
        rw [hr, pow_succ]
        exact dvd_mul_left 2 _
      have hbit : bitAt (S + if P (Fin.last m) = true then 2 ^ m else 0) k = bitAt S k := by
        split_ifs
        · unfold bitAt
          have hdiv : (S + 2 ^ m) / 2 ^ k = S / 2 ^ k + 2 ^ (m - k) := by
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
          rw [hdiv]
          obtain ⟨q, hq⟩ := heven
          rw [hq, Nat.add_mul_mod_self_left]
        · simp
      rw [hbit]
      have hih := ih (fun i => P i.castSucc) k hkm
      simpa [S, Fin.castSucc] using hih
    · have hkeq : k = m := by omega
      subst hkeq
      have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
      rw [hlast]
      cases hPl : P (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [bitAt_eq_false, Nat.div_eq_of_lt hSlt]
      · simp only [↓reduceIte]
        rw [bitAt_eq_true]
        have hdiv : (S + 2 ^ k) / 2 ^ k = 1 := by
          have : S + 2 ^ k = S + 1 * 2 ^ k := by omega
          rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hSlt, Nat.zero_add]
        rw [hdiv]

/-- Any `(n+1)`-vertex tournament whose `n`-vertex prefix matches `codeToTourney n g`
(with `g < 2 ^ (n * (n - 1) / 2)`) matches `codeToTourney (n + 1) (extCode n g mask)`
for some `mask < 2 ^ n`. -/
theorem tourney_extend_decomp {n g : ℕ} (hg : g < 2 ^ (n * (n - 1) / 2))
    (T : Tournament (n + 1))
    (hpref : ∀ u v : Fin n, T.edge u.castSucc v.castSucc ↔ (codeToTourney n g).edge u v) :
    ∃ mask : ℕ, mask < 2 ^ n ∧
      ∀ u v : Fin (n + 1), T.edge u v ↔ (codeToTourney (n + 1) (extCode n g mask)).edge u v := by
  classical
  let P : Fin n → Bool := fun i => decide (T.edge i.castSucc (Fin.last n))
  let mask : ℕ := ∑ i : Fin n, if P i then 2 ^ i.val else 0
  have hmlt : mask < 2 ^ n := by
    have hle : mask ≤ ∑ i : Fin n, 2 ^ i.val := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    rw [sum_two_pow_fin n] at hle
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  refine ⟨mask, hmlt, fun u v => ?_⟩
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · have hu' : u = (⟨u.val, hu⟩ : Fin n).castSucc := Fin.ext rfl
    have hv' : v = (⟨v.val, hv⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hu', hv', hpref]
    change bitEdge g u.val v.val = true ↔ bitEdge (extCode n g mask) u.val v.val = true
    rw [bitEdge_extCode_lt hu hv]
  · have hv_eq : v = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    have hu' : u = (⟨u.val, hu⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hu', hv_eq]
    change T.edge (⟨u.val, hu⟩ : Fin n).castSucc (Fin.last n) ↔
      bitEdge (extCode n g mask) u.val n = true
    rw [bitEdge_extCode_right hg hu, bitAt_sum_fin P u.val hu]
    simp [P]
  · have hu_eq : u = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    have hv' : v = (⟨v.val, hv⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hu_eq, hv']
    change T.edge (Fin.last n) (⟨v.val, hv⟩ : Fin n).castSucc ↔
      bitEdge (extCode n g mask) n v.val = true
    rw [bitEdge_extCode_left hg hv, bitAt_sum_fin P v.val hv]
    have hne : (Fin.last n : Fin (n + 1)) ≠ (⟨v.val, hv⟩ : Fin n).castSucc := by
      intro h; have := congrArg Fin.val h; simp [Fin.last, Fin.castSucc] at this; omega
    rw [← T.not_edge_iff_edge_symm hne.symm]
    simp [P]
  · have hu_eq : u = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    have hv_eq : v = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    subst hu_eq; subst hv_eq
    exact ⟨fun h => absurd h (T.irrefl _), fun h => absurd h ((codeToTourney _ _).irrefl _)⟩

end BitmaskTournaments

section TournamentIsomorphism

/-- Tournament isomorphism: `T₁` is isomorphic to `T₂` iff there is a vertex bijection
`e : Fin n ≃ Fin n` preserving directed edges. -/
def TourneyIso {n : ℕ} (T₁ T₂ : Tournament n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ u v : Fin n, T₁.edge (e u) (e v) ↔ T₂.edge u v

theorem tourneyIso_refl {n : ℕ} (T : Tournament n) : TourneyIso T T :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem tourneyIso_symm {n : ℕ} {T₁ T₂ : Tournament n} (h : TourneyIso T₁ T₂) :
    TourneyIso T₂ T₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun u v => ?_⟩
  have := he (e.symm u) (e.symm v)
  simpa using this.symm

theorem tourneyIso_trans {n : ℕ} {T₁ T₂ T₃ : Tournament n}
    (h12 : TourneyIso T₁ T₂) (h23 : TourneyIso T₂ T₃) : TourneyIso T₁ T₃ := by
  rcases h12 with ⟨e1, he1⟩
  rcases h23 with ⟨e2, he2⟩
  refine ⟨e2.trans e1, fun u v => ?_⟩
  exact (he1 (e2 u) (e2 v)).trans (he2 u v)

theorem tourneyIso_equiv (n : ℕ) : Equivalence (@TourneyIso n) :=
  ⟨fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩,
   fun h => Exists.elim h fun e he => ⟨e.symm, fun u v =>
     ⟨fun hu => (congrArg₂ _ (e.apply_symm_apply u) (e.apply_symm_apply v)).mp ((he (e.symm u) (e.symm v)).2 hu),
      fun hu => (he (e.symm u) (e.symm v)).1 ((congrArg₂ _ (e.apply_symm_apply u) (e.apply_symm_apply v)).mpr hu)⟩⟩,
   fun h1 h2 => Exists.elim h1 fun e1 he1 => Exists.elim h2 fun e2 he2 =>
     ⟨e2.trans e1, fun u v => (he1 (e2 u) (e2 v)).trans (he2 u v)⟩⟩

/-- Setoid of tournament isomorphism on `Tournament n`. -/
def tourneySetoid (n : ℕ) : Setoid (Tournament n) :=
  ⟨TourneyIso, tourneyIso_equiv n⟩

/-- Isomorphism classes of `n`-vertex tournaments. -/
abbrev TourneyClass (n : ℕ) := Quotient (tourneySetoid n)

/-- `T` is `(k, l)`-walk-good: admits an edge colouring avoiding `k`-flashes and `l`-rainbows (walks). -/
def WalkGood (k l : ℕ) {n : ℕ} (T : Tournament n) : Prop :=
  ∃ (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k l T c

/-- `T` is `(k, l)`-path-good: admits an edge colouring avoiding monochromatic `k`-paths and rainbow `l`-paths. -/
def PathGood (k l : ℕ) {n : ℕ} (T : Tournament n) : Prop :=
  ∃ (C : Type) (c : Fin n → Fin n → C), AvoidsPath k l T c

theorem walkGood_implies_pathGood {n k l : ℕ} {T : Tournament n}
    (h : WalkGood k l T) : PathGood k l T := by
  rcases h with ⟨C, c, hc⟩
  exact ⟨C, c, avoidsWalk_implies_avoidsPath hc⟩

theorem avoidsWalk_congr {n k l : ℕ} {C : Type*} {T₁ T₂ : Tournament n} {c : Fin n → Fin n → C}
    (heq : ∀ u v, T₁.edge u v ↔ T₂.edge u v) (h : AvoidsWalk k l T₁ c) : AvoidsWalk k l T₂ c := by
  have hT : T₁ = T₂ := by
    cases T₁; cases T₂; simp only [Tournament.mk.injEq]
    funext u v; exact propext (heq u v)
  rwa [← hT]

theorem avoidsPath_congr {n k l : ℕ} {C : Type*} {T₁ T₂ : Tournament n} {c : Fin n → Fin n → C}
    (heq : ∀ u v, T₁.edge u v ↔ T₂.edge u v) (h : AvoidsPath k l T₁ c) : AvoidsPath k l T₂ c := by
  have hT : T₁ = T₂ := by
    cases T₁; cases T₂; simp only [Tournament.mk.injEq]
    funext u v; exact propext (heq u v)
  rwa [← hT]

theorem walkGood_of_iso {n k l : ℕ} {T₁ T₂ : Tournament n}
    (hiso : TourneyIso T₁ T₂) (h : WalkGood k l T₁) : WalkGood k l T₂ := by
  rcases hiso with ⟨e, he⟩
  rcases h with ⟨C, c, hc⟩
  refine ⟨C, fun u v => c (e u) (e v), ?_⟩
  exact avoidsWalk_congr he ((avoidsWalk_iso T₁ c e).2 hc)

theorem walkGood_iff_of_iso {n k l : ℕ} {T₁ T₂ : Tournament n}
    (hiso : TourneyIso T₁ T₂) : WalkGood k l T₁ ↔ WalkGood k l T₂ :=
  let fwd : ∀ {A B : Tournament n}, TourneyIso A B → WalkGood k l A → WalkGood k l B :=
    fun hIso hGood =>
      Exists.elim hIso fun e he =>
      Exists.elim hGood fun C hC =>
      Exists.elim hC fun c hc =>
        ⟨C, fun u v => c (e u) (e v),
         fun hmw => Exists.elim hmw fun w hw => Exists.elim hw fun col hcol =>
           hc.1 ⟨⟨fun i => e (w.vert i), fun i => (he _ _).2 (w.step i)⟩, col, hcol⟩,
         fun hrw => Exists.elim hrw fun w hw =>
           hc.2 ⟨⟨fun i => e (w.vert i), fun i => (he _ _).2 (w.step i)⟩, hw⟩⟩
  ⟨fwd hiso, fwd ((tourneyIso_equiv n).symm hiso)⟩

theorem pathGood_of_iso {n k l : ℕ} {T₁ T₂ : Tournament n}
    (hiso : TourneyIso T₁ T₂) (h : PathGood k l T₁) : PathGood k l T₂ := by
  rcases hiso with ⟨e, he⟩
  rcases h with ⟨C, c, hc⟩
  refine ⟨C, fun u v => c (e u) (e v), ?_⟩
  exact avoidsPath_congr he ((avoidsPath_iso T₁ c e).2 hc)

theorem pathGood_iff_of_iso {n k l : ℕ} {T₁ T₂ : Tournament n}
    (hiso : TourneyIso T₁ T₂) : PathGood k l T₁ ↔ PathGood k l T₂ :=
  ⟨pathGood_of_iso hiso, pathGood_of_iso (tourneyIso_symm hiso)⟩

theorem hasGridEmbedding_of_iso {n k d : ℕ} {T₁ T₂ : Tournament n}
    (hiso : TourneyIso T₁ T₂) (h : HasGridEmbedding T₁ k d) : HasGridEmbedding T₂ k d := by
  rcases hiso with ⟨e, he⟩
  rcases h with ⟨φ, hinj, hinc⟩
  exact ⟨fun u => φ (e u), hinj.comp e.injective, fun u v huv => hinc (e u) (e v) ((he u v).2 huv)⟩

theorem hasGridEmbedding_iff_of_iso {n k d : ℕ} {T₁ T₂ : Tournament n}
    (hiso : TourneyIso T₁ T₂) : HasGridEmbedding T₁ k d ↔ HasGridEmbedding T₂ k d :=
  ⟨hasGridEmbedding_of_iso hiso, hasGridEmbedding_of_iso (tourneyIso_symm hiso)⟩

/-- Lift an isomorphism-invariant predicate `P` on `Tournament n` to `TourneyClass n`. -/
def ClassPred {n : ℕ} (P : Tournament n → Prop)
    (hP : ∀ {T₁ T₂}, TourneyIso T₁ T₂ → (P T₁ ↔ P T₂)) : TourneyClass n → Prop :=
  Quotient.lift P (fun _ _ h => propext (hP h))

/-- Exact isomorphism-class cardinality theorem: if `L : List ℕ` is a pairwise non-isomorphic
complete list of representatives for an isomorphism-invariant predicate `P` on `Tournament n`,
then the subtype of `P`-satisfying isomorphism classes is in bijection with `Fin L.length`
and has exact cardinality `Nat.card = L.length`. -/
theorem card_classes_eq_of_complete_reps {n : ℕ} (P : Tournament n → Prop)
    (hP : ∀ {T₁ T₂}, TourneyIso T₁ T₂ → (P T₁ ↔ P T₂))
    (L : List ℕ)
    (hmem : ∀ c ∈ L, P (codeToTourney n c))
    (hcov : ∀ T : Tournament n, P T → ∃ c ∈ L, TourneyIso T (codeToTourney n c))
    (hdist : ∀ (i j : Fin L.length), i ≠ j →
      ¬ TourneyIso (codeToTourney n L[i.val]) (codeToTourney n L[j.val])) :
    Nonempty (Fin L.length ≃ { q : TourneyClass n // ClassPred P hP q }) ∧
    Nat.card { q : TourneyClass n // ClassPred P hP q } = L.length := by
  let f : Fin L.length → { q : TourneyClass n // ClassPred P hP q } := fun i =>
    ⟨Quotient.mk (tourneySetoid n) (codeToTourney n L[i.val]), hmem L[i.val] (List.getElem_mem _)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro i j hij
      by_contra hne
      have hq : Quotient.mk (tourneySetoid n) (codeToTourney n L[i.val]) =
          Quotient.mk (tourneySetoid n) (codeToTourney n L[j.val]) := congrArg Subtype.val hij
      exact hdist i j hne (Quotient.exact (s := tourneySetoid n) hq)
    · rintro ⟨q, hq⟩
      induction q using Quotient.ind with
      | _ T =>
        rcases hcov T hq with ⟨c, hc, hiso⟩
        rcases List.mem_iff_getElem.1 hc with ⟨idx, hidx, rfl⟩
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        exact Quotient.sound (s := tourneySetoid n) (tourneyIso_symm hiso)
  let eqv := Equiv.ofBijective f hf_bij
  exact ⟨⟨eqv⟩, by rw [Nat.card_congr eqv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- Unique 1-vertex tournament matches `codeToTourney 1 0`. -/
theorem tourney_one_iso (T : Tournament 1) : TourneyIso T (codeToTourney 1 0) := by
  refine ⟨Equiv.refl _, fun u v => ?_⟩
  have huv : u = v := Fin.ext (by omega)
  subst huv
  exact ⟨fun h => absurd h (T.irrefl _), fun h => absurd h ((codeToTourney 1 0).irrefl _)⟩

/-- Extend a permutation `e : Fin n ≃ Fin n` to `Fin (n + 1) ≃ Fin (n + 1)` fixing `Fin.last n`. -/
def extendEquivLast {n : ℕ} (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun i := if h : i.val < n then (e ⟨i.val, h⟩).castSucc else Fin.last n
  invFun i := if h : i.val < n then (e.symm ⟨i.val, h⟩).castSucc else Fin.last n
  left_inv i := by
    by_cases h : i.val < n
    · have hlt : (e ⟨i.val, h⟩).castSucc.val < n := (e ⟨i.val, h⟩).isLt
      simp only [h, hlt, ↓reduceDIte]
      have : (⟨(e ⟨i.val, h⟩).castSucc.val, hlt⟩ : Fin n) = e ⟨i.val, h⟩ := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · have hnot : ¬ (Fin.last n : Fin (n + 1)).val < n := by simp [Fin.last]
      simp only [h, hnot, ↓reduceDIte]
      exact Fin.ext (by simp [Fin.last]; omega)
  right_inv i := by
    by_cases h : i.val < n
    · have hlt : (e.symm ⟨i.val, h⟩).castSucc.val < n := (e.symm ⟨i.val, h⟩).isLt
      simp only [h, hlt, ↓reduceDIte]
      have : (⟨(e.symm ⟨i.val, h⟩).castSucc.val, hlt⟩ : Fin n) = e.symm ⟨i.val, h⟩ := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · have hnot : ¬ (Fin.last n : Fin (n + 1)).val < n := by simp [Fin.last]
      simp only [h, hnot, ↓reduceDIte]
      exact Fin.ext (by simp [Fin.last]; omega)

end TournamentIsomorphism

section DirectLRATBridge

/-- Monomorphic Boolean equivalence relation on edge indices for fast direct LRAT proof terms. -/
structure EqRel where
  eq : ℕ → ℕ → Bool
  symm : ∀ a b, eq a b = true → eq b a = true
  trans : ∀ a b c, eq a b = true → eq b c = true → eq a c = true

theorem of_f {b : Bool} (h : b = false → False) : b = true := by
  cases b with | false => exact (h rfl).elim | true => rfl

theorem of_t {b : Bool} (h : b = true → False) : b = false := by
  cases b with | true => exact (h rfl).elim | false => rfl

theorem ctf {b : Bool} (ht : b = true) (hf : b = false) : False := by
  rw [ht] at hf; cases hf

theorem EqRel.symmF (R : EqRel) {a b : ℕ} (h : R.eq a b = false) : R.eq b a = false :=
  of_t fun ht => ctf (R.symm b a ht) h

theorem EqRel.transF1 (R : EqRel) {a b c : ℕ} (h1 : R.eq b c = true) (h2 : R.eq a c = false) :
    R.eq a b = false :=
  of_t fun ht => ctf (R.trans a b c ht h1) h2

theorem EqRel.transF2 (R : EqRel) {a b c : ℕ} (h1 : R.eq a b = true) (h2 : R.eq a c = false) :
    R.eq b c = false :=
  of_t fun ht => ctf (R.trans a b c h1 ht) h2

theorem EqRel.transC (R : EqRel) {a b c : ℕ}
    (h1 : R.eq a b = true) (h2 : R.eq b c = true) (h3 : R.eq a c = false) : False :=
  ctf (R.trans a b c h1 h2) h3

theorem m3_0 {b1 b2 : Bool} (hm : b1 = true → b2 = true → False) (h2 : b2 = true) : b1 = false :=
  of_t fun h1 => hm h1 h2

theorem m3_1 {b1 b2 : Bool} (hm : b1 = true → b2 = true → False) (h1 : b1 = true) : b2 = false :=
  of_t fun h2 => hm h1 h2

theorem r3_0 {b1 b2 b3 : Bool}
    (hr : b1 = false → b2 = false → b3 = false → False)
    (h2 : b2 = false) (h3 : b3 = false) : b1 = true :=
  of_f fun h1 => hr h1 h2 h3

theorem r3_1 {b1 b2 b3 : Bool}
    (hr : b1 = false → b2 = false → b3 = false → False)
    (h1 : b1 = false) (h3 : b3 = false) : b2 = true :=
  of_f fun h2 => hr h1 h2 h3

theorem r3_2 {b1 b2 b3 : Bool}
    (hr : b1 = false → b2 = false → b3 = false → False)
    (h1 : b1 = false) (h2 : b2 = false) : b3 = true :=
  of_f fun h3 => hr h1 h2 h3

theorem r4_0 {b0 b1 b2 b3 b4 b5 : Bool}
    (hr : b0 = false → b1 = false → b2 = false → b3 = false → b4 = false → b5 = false → False)
    (h1 : b1 = false) (h2 : b2 = false) (h3 : b3 = false) (h4 : b4 = false) (h5 : b5 = false) :
    b0 = true :=
  of_f fun h0 => hr h0 h1 h2 h3 h4 h5

theorem r4_1 {b0 b1 b2 b3 b4 b5 : Bool}
    (hr : b0 = false → b1 = false → b2 = false → b3 = false → b4 = false → b5 = false → False)
    (h0 : b0 = false) (h2 : b2 = false) (h3 : b3 = false) (h4 : b4 = false) (h5 : b5 = false) :
    b1 = true :=
  of_f fun h1 => hr h0 h1 h2 h3 h4 h5

theorem r4_2 {b0 b1 b2 b3 b4 b5 : Bool}
    (hr : b0 = false → b1 = false → b2 = false → b3 = false → b4 = false → b5 = false → False)
    (h0 : b0 = false) (h1 : b1 = false) (h3 : b3 = false) (h4 : b4 = false) (h5 : b5 = false) :
    b2 = true :=
  of_f fun h2 => hr h0 h1 h2 h3 h4 h5

theorem r4_3 {b0 b1 b2 b3 b4 b5 : Bool}
    (hr : b0 = false → b1 = false → b2 = false → b3 = false → b4 = false → b5 = false → False)
    (h0 : b0 = false) (h1 : b1 = false) (h2 : b2 = false) (h4 : b4 = false) (h5 : b5 = false) :
    b3 = true :=
  of_f fun h3 => hr h0 h1 h2 h3 h4 h5

theorem r4_4 {b0 b1 b2 b3 b4 b5 : Bool}
    (hr : b0 = false → b1 = false → b2 = false → b3 = false → b4 = false → b5 = false → False)
    (h0 : b0 = false) (h1 : b1 = false) (h2 : b2 = false) (h3 : b3 = false) (h5 : b5 = false) :
    b4 = true :=
  of_f fun h4 => hr h0 h1 h2 h3 h4 h5

theorem r4_5 {b0 b1 b2 b3 b4 b5 : Bool}
    (hr : b0 = false → b1 = false → b2 = false → b3 = false → b4 = false → b5 = false → False)
    (h0 : b0 = false) (h1 : b1 = false) (h2 : b2 = false) (h3 : b3 = false) (h4 : b4 = false) :
    b5 = true :=
  of_f fun h5 => hr h0 h1 h2 h3 h4 h5

/-- Undirected colour lookup on triangular edge index `e`. -/
noncomputable def triColor (n code : ℕ) {C : Type} (c : Fin n → Fin n → C) (e : ℕ) : Option C :=
  open Classical in
  if hex : ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ triIdx p.1.val p.2.val = e then
    let p := Classical.choose hex
    some (if (codeToTourney n code).edge p.1 p.2 then c p.1 p.2 else c p.2 p.1)
  else none

theorem triColor_eq_of_edge (n code : ℕ) {C : Type} (c : Fin n → Fin n → C)
    {u v : Fin n} (huv : (codeToTourney n code).edge u v) :
    triColor n code c (triIdxU u.val v.val) = some (c u v) := by
  classical
  have hne : u.val ≠ v.val := Fin.val_ne_of_ne ((codeToTourney n code).ne_of_edge huv)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [triIdxU_eq_triIdx_of_lt hlt]
    have hex : ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ triIdx p.1.val p.2.val = triIdx u.val v.val :=
      ⟨(u, v), hlt, rfl⟩
    unfold triColor
    simp only [hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    rcases triIdx_inj hsp.1 hlt hsp.2 with ⟨h1, h2⟩
    have hp1 : (Classical.choose hex).1 = u := Fin.ext h1
    have hp2 : (Classical.choose hex).2 = v := Fin.ext h2
    rw [hp1, hp2]
    simp [huv]
  · rw [triIdxU_comm, triIdxU_eq_triIdx_of_lt hgt]
    have hex : ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ triIdx p.1.val p.2.val = triIdx v.val u.val :=
      ⟨(v, u), hgt, rfl⟩
    unfold triColor
    simp only [hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    rcases triIdx_inj hsp.1 hgt hsp.2 with ⟨h1, h2⟩
    have hp1 : (Classical.choose hex).1 = v := Fin.ext h1
    have hp2 : (Classical.choose hex).2 = u := Fin.ext h2
    rw [hp1, hp2]
    have hnot : ¬ (codeToTourney n code).edge v u := (codeToTourney n code).asym u v huv
    simp [hnot]

/-- Equivalence relation induced by an edge colouring `c` on triangular edge indices. -/
noncomputable def mkEqRel (n code : ℕ) {C : Type} (c : Fin n → Fin n → C) : EqRel where
  eq a b := open Classical in decide (triColor n code c a = triColor n code c b)
  symm a b h := by
    classical
    simp only [decide_eq_true_eq] at h ⊢
    exact h.symm
  trans a b d h1 h2 := by
    classical
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    exact h1.trans h2

theorem mkEqRel_eq_true_iff (n code : ℕ) {C : Type} (c : Fin n → Fin n → C)
    {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : (codeToTourney n code).edge u₁ v₁) (h2 : (codeToTourney n code).edge u₂ v₂) :
    (mkEqRel n code c).eq (triIdxU u₁.val v₁.val) (triIdxU u₂.val v₂.val) = true ↔
      c u₁ v₁ = c u₂ v₂ := by
  classical
  simp only [mkEqRel, decide_eq_true_eq,
    triColor_eq_of_edge n code c h1, triColor_eq_of_edge n code c h2, Option.some.injEq]

theorem mkEqRel_eq_false_iff (n code : ℕ) {C : Type} (c : Fin n → Fin n → C)
    {u₁ v₁ u₂ v₂ : Fin n}
    (h1 : (codeToTourney n code).edge u₁ v₁) (h2 : (codeToTourney n code).edge u₂ v₂) :
    (mkEqRel n code c).eq (triIdxU u₁.val v₁.val) (triIdxU u₂.val v₂.val) = false ↔
      c u₁ v₁ ≠ c u₂ v₂ := by
  rw [← Bool.not_eq_true, mkEqRel_eq_true_iff n code c h1 h2]

def checkP2 (n code v0 v1 v2 : ℕ) : Bool :=
  Nat.blt v0 n && Nat.blt v1 n && Nat.blt v2 n &&
  !(Nat.beq v0 v1) && !(Nat.beq v0 v2) && !(Nat.beq v1 v2) &&
  bitEdge code v0 v1 && bitEdge code v1 v2

def checkP3 (n code v0 v1 v2 v3 : ℕ) : Bool :=
  Nat.blt v0 n && Nat.blt v1 n && Nat.blt v2 n && Nat.blt v3 n &&
  !(Nat.beq v0 v1) && !(Nat.beq v0 v2) && !(Nat.beq v0 v3) &&
  !(Nat.beq v1 v2) && !(Nat.beq v1 v3) && !(Nat.beq v2 v3) &&
  bitEdge code v0 v1 && bitEdge code v1 v2 && bitEdge code v2 v3

def checkW3 (n code v0 v1 v2 v3 : ℕ) : Bool :=
  Nat.blt v0 n && Nat.blt v1 n && Nat.blt v2 n && Nat.blt v3 n &&
  bitEdge code v0 v1 && bitEdge code v1 v2 && bitEdge code v2 v3

def checkP4 (n code v0 v1 v2 v3 v4 : ℕ) : Bool :=
  Nat.blt v0 n && Nat.blt v1 n && Nat.blt v2 n && Nat.blt v3 n && Nat.blt v4 n &&
  !(Nat.beq v0 v1) && !(Nat.beq v0 v2) && !(Nat.beq v0 v3) && !(Nat.beq v0 v4) &&
  !(Nat.beq v1 v2) && !(Nat.beq v1 v3) && !(Nat.beq v1 v4) &&
  !(Nat.beq v2 v3) && !(Nat.beq v2 v4) && !(Nat.beq v3 v4) &&
  bitEdge code v0 v1 && bitEdge code v1 v2 && bitEdge code v2 v3 && bitEdge code v3 v4

/-- Soundness of a monochromatic 2-path exclusion clause for `AvoidsPath 2 l`. -/
theorem hm2_of {n code : ℕ} {C : Type} {c : Fin n → Fin n → C}
    (hno : ¬ HasMonoPath (codeToTourney n code) c 2)
    (v0 v1 v2 : ℕ) (hchk : checkP2 n code v0 v1 v2 = true) :
    (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v1 v2) = false := by
  unfold checkP2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_blt_eq_true, nat_beq_eq_false] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, h01⟩, h02⟩, h12⟩, he01⟩, he12⟩
  let u0 : Fin n := ⟨v0, hv0⟩
  let u1 : Fin n := ⟨v1, hv1⟩
  let u2 : Fin n := ⟨v2, hv2⟩
  have e01 : (codeToTourney n code).edge u0 u1 := he01
  have e12 : (codeToTourney n code).edge u1 u2 := he12
  rw [mkEqRel_eq_false_iff n code c e01 e12]
  intro heq
  apply hno
  refine ⟨mkPath2 e01 e12 (fun h => h02 (congrArg Fin.val h)), c u0 u1, fun i => ?_⟩
  fin_cases i
  · rfl
  · exact heq.symm

/-- Soundness of a monochromatic 3-path exclusion clause for `AvoidsPath 3 l`. -/
theorem hm3_of {n code : ℕ} {C : Type} {c : Fin n → Fin n → C}
    (hno : ¬ HasMonoPath (codeToTourney n code) c 3)
    (v0 v1 v2 v3 : ℕ) (hchk : checkP3 n code v0 v1 v2 v3 = true)
    (h01 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v1 v2) = true)
    (h12 : (mkEqRel n code c).eq (triIdxU v1 v2) (triIdxU v2 v3) = true) : False := by
  unfold checkP3 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_blt_eq_true, nat_beq_eq_false] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, _⟩, h02⟩, h03⟩, _⟩, h13⟩, _⟩, he01⟩, he12⟩, he23⟩
  let u0 : Fin n := ⟨v0, hv0⟩
  let u1 : Fin n := ⟨v1, hv1⟩
  let u2 : Fin n := ⟨v2, hv2⟩
  let u3 : Fin n := ⟨v3, hv3⟩
  have e01 : (codeToTourney n code).edge u0 u1 := he01
  have e12 : (codeToTourney n code).edge u1 u2 := he12
  have e23 : (codeToTourney n code).edge u2 u3 := he23
  have hc01 : c u0 u1 = c u1 u2 := (mkEqRel_eq_true_iff n code c e01 e12).1 h01
  have hc12 : c u1 u2 = c u2 u3 := (mkEqRel_eq_true_iff n code c e12 e23).1 h12
  apply hno
  refine ⟨mkPath3 e01 e12 e23 (fun h => h02 (congrArg Fin.val h))
    (fun h => h03 (congrArg Fin.val h)) (fun h => h13 (congrArg Fin.val h)), c u0 u1, fun i => ?_⟩
  fin_cases i
  · rfl
  · exact hc01.symm
  · exact (hc01.trans hc12).symm

/-- Soundness of a rainbow 3-path exclusion clause for `AvoidsPath k 3`. -/
theorem hr3_of {n code : ℕ} {C : Type} {c : Fin n → Fin n → C}
    (hno : ¬ HasRainbowPath (codeToTourney n code) c 3)
    (v0 v1 v2 v3 : ℕ) (hchk : checkP3 n code v0 v1 v2 v3 = true)
    (h01 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v1 v2) = false)
    (h02 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v2 v3) = false)
    (h12 : (mkEqRel n code c).eq (triIdxU v1 v2) (triIdxU v2 v3) = false) : False := by
  unfold checkP3 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_blt_eq_true, nat_beq_eq_false] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, _⟩, hn02⟩, hn03⟩, _⟩, hn13⟩, _⟩, he01⟩, he12⟩, he23⟩
  let u0 : Fin n := ⟨v0, hv0⟩
  let u1 : Fin n := ⟨v1, hv1⟩
  let u2 : Fin n := ⟨v2, hv2⟩
  let u3 : Fin n := ⟨v3, hv3⟩
  have e01 : (codeToTourney n code).edge u0 u1 := he01
  have e12 : (codeToTourney n code).edge u1 u2 := he12
  have e23 : (codeToTourney n code).edge u2 u3 := he23
  have hc01 : c u0 u1 ≠ c u1 u2 := (mkEqRel_eq_false_iff n code c e01 e12).1 h01
  have hc02 : c u0 u1 ≠ c u2 u3 := (mkEqRel_eq_false_iff n code c e01 e23).1 h02
  have hc12 : c u1 u2 ≠ c u2 u3 := (mkEqRel_eq_false_iff n code c e12 e23).1 h12
  apply hno
  refine ⟨mkPath3 e01 e12 e23 (fun h => hn02 (congrArg Fin.val h))
    (fun h => hn03 (congrArg Fin.val h)) (fun h => hn13 (congrArg Fin.val h)), fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hc01
  · exact hc02
  · exact hc01.symm
  · exact absurd rfl hij
  · exact hc12
  · exact hc02.symm
  · exact hc12.symm
  · exact absurd rfl hij

/-- Helper: construct a `DirWalk T 3` from four vertices `a → b → d → e`. -/
def mkWalk3 {n : ℕ} {T : Tournament n} {a b d e : Fin n}
    (hab : T.edge a b) (hbd : T.edge b d) (hde : T.edge d e) : DirWalk T 3 where
  vert i :=
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => d
    | ⟨3, _⟩ => e
  step i := by
    fin_cases i
    · exact hab
    · exact hbd
    · exact hde

/-- Soundness of a monochromatic 3-walk exclusion clause for `AvoidsWalk 3 l`. -/
theorem hm3w_of {n code : ℕ} {C : Type} {c : Fin n → Fin n → C}
    (hno : ¬ HasMonoWalk (codeToTourney n code) c 3)
    (v0 v1 v2 v3 : ℕ) (hchk : checkW3 n code v0 v1 v2 v3 = true)
    (h01 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v1 v2) = true)
    (h12 : (mkEqRel n code c).eq (triIdxU v1 v2) (triIdxU v2 v3) = true) : False := by
  unfold checkW3 at hchk
  simp only [Bool.and_eq_true, nat_blt_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, he01⟩, he12⟩, he23⟩
  let u0 : Fin n := ⟨v0, hv0⟩
  let u1 : Fin n := ⟨v1, hv1⟩
  let u2 : Fin n := ⟨v2, hv2⟩
  let u3 : Fin n := ⟨v3, hv3⟩
  have e01 : (codeToTourney n code).edge u0 u1 := he01
  have e12 : (codeToTourney n code).edge u1 u2 := he12
  have e23 : (codeToTourney n code).edge u2 u3 := he23
  have hc01 : c u0 u1 = c u1 u2 := (mkEqRel_eq_true_iff n code c e01 e12).1 h01
  have hc12 : c u1 u2 = c u2 u3 := (mkEqRel_eq_true_iff n code c e12 e23).1 h12
  apply hno
  refine ⟨mkWalk3 e01 e12 e23, c u0 u1, fun i => ?_⟩
  fin_cases i
  · rfl
  · exact hc01.symm
  · exact (hc01.trans hc12).symm

/-- Soundness of a rainbow 3-walk exclusion clause for `AvoidsWalk k 3`. -/
theorem hr3w_of {n code : ℕ} {C : Type} {c : Fin n → Fin n → C}
    (hno : ¬ HasRainbowWalk (codeToTourney n code) c 3)
    (v0 v1 v2 v3 : ℕ) (hchk : checkW3 n code v0 v1 v2 v3 = true)
    (h01 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v1 v2) = false)
    (h02 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v2 v3) = false)
    (h12 : (mkEqRel n code c).eq (triIdxU v1 v2) (triIdxU v2 v3) = false) : False := by
  unfold checkW3 at hchk
  simp only [Bool.and_eq_true, nat_blt_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, he01⟩, he12⟩, he23⟩
  let u0 : Fin n := ⟨v0, hv0⟩
  let u1 : Fin n := ⟨v1, hv1⟩
  let u2 : Fin n := ⟨v2, hv2⟩
  let u3 : Fin n := ⟨v3, hv3⟩
  have e01 : (codeToTourney n code).edge u0 u1 := he01
  have e12 : (codeToTourney n code).edge u1 u2 := he12
  have e23 : (codeToTourney n code).edge u2 u3 := he23
  have hc01 : c u0 u1 ≠ c u1 u2 := (mkEqRel_eq_false_iff n code c e01 e12).1 h01
  have hc02 : c u0 u1 ≠ c u2 u3 := (mkEqRel_eq_false_iff n code c e01 e23).1 h02
  have hc12 : c u1 u2 ≠ c u2 u3 := (mkEqRel_eq_false_iff n code c e12 e23).1 h12
  apply hno
  refine ⟨mkWalk3 e01 e12 e23, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hc01
  · exact hc02
  · exact hc01.symm
  · exact absurd rfl hij
  · exact hc12
  · exact hc02.symm
  · exact hc12.symm
  · exact absurd rfl hij

/-- Helper: construct a `DirPath T 4` from five pairwise distinct vertices `u0 → u1 → u2 → u3 → u4`. -/
def mkPath4 {n : ℕ} {T : Tournament n} {u0 u1 u2 u3 u4 : Fin n}
    (e01 : T.edge u0 u1) (e12 : T.edge u1 u2) (e23 : T.edge u2 u3) (e34 : T.edge u3 u4)
    (n02 : u0 ≠ u2) (n03 : u0 ≠ u3) (n04 : u0 ≠ u4)
    (n13 : u1 ≠ u3) (n14 : u1 ≠ u4) (n24 : u2 ≠ u4) : DirPath T 4 where
  vert i :=
    match i with
    | ⟨0, _⟩ => u0
    | ⟨1, _⟩ => u1
    | ⟨2, _⟩ => u2
    | ⟨3, _⟩ => u3
    | ⟨4, _⟩ => u4
  step i := by
    fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
  inj := by
    have n01 := T.ne_of_edge e01
    have n12 := T.ne_of_edge e12
    have n23 := T.ne_of_edge e23
    have n34 := T.ne_of_edge e34
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd hab n01 | exact absurd hab.symm n01
      | exact absurd hab n02 | exact absurd hab.symm n02
      | exact absurd hab n03 | exact absurd hab.symm n03
      | exact absurd hab n04 | exact absurd hab.symm n04
      | exact absurd hab n12 | exact absurd hab.symm n12
      | exact absurd hab n13 | exact absurd hab.symm n13
      | exact absurd hab n14 | exact absurd hab.symm n14
      | exact absurd hab n23 | exact absurd hab.symm n23
      | exact absurd hab n24 | exact absurd hab.symm n24
      | exact absurd hab n34 | exact absurd hab.symm n34

/-- Soundness of a rainbow 4-path exclusion clause for `AvoidsPath k 4`. -/
theorem hr4_of {n code : ℕ} {C : Type} {c : Fin n → Fin n → C}
    (hno : ¬ HasRainbowPath (codeToTourney n code) c 4)
    (v0 v1 v2 v3 v4 : ℕ) (hchk : checkP4 n code v0 v1 v2 v3 v4 = true)
    (h01 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v1 v2) = false)
    (h02 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v2 v3) = false)
    (h03 : (mkEqRel n code c).eq (triIdxU v0 v1) (triIdxU v3 v4) = false)
    (h12 : (mkEqRel n code c).eq (triIdxU v1 v2) (triIdxU v2 v3) = false)
    (h13 : (mkEqRel n code c).eq (triIdxU v1 v2) (triIdxU v3 v4) = false)
    (h23 : (mkEqRel n code c).eq (triIdxU v2 v3) (triIdxU v3 v4) = false) : False := by
  unfold checkP4 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_blt_eq_true, nat_beq_eq_false] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, _⟩, hn02⟩, hn03⟩, hn04⟩, _⟩,
    hn13⟩, hn14⟩, _⟩, hn24⟩, _⟩, he01⟩, he12⟩, he23⟩, he34⟩
  let u0 : Fin n := ⟨v0, hv0⟩
  let u1 : Fin n := ⟨v1, hv1⟩
  let u2 : Fin n := ⟨v2, hv2⟩
  let u3 : Fin n := ⟨v3, hv3⟩
  let u4 : Fin n := ⟨v4, hv4⟩
  have e01 : (codeToTourney n code).edge u0 u1 := he01
  have e12 : (codeToTourney n code).edge u1 u2 := he12
  have e23 : (codeToTourney n code).edge u2 u3 := he23
  have e34 : (codeToTourney n code).edge u3 u4 := he34
  have hc01 : c u0 u1 ≠ c u1 u2 := (mkEqRel_eq_false_iff n code c e01 e12).1 h01
  have hc02 : c u0 u1 ≠ c u2 u3 := (mkEqRel_eq_false_iff n code c e01 e23).1 h02
  have hc03 : c u0 u1 ≠ c u3 u4 := (mkEqRel_eq_false_iff n code c e01 e34).1 h03
  have hc12 : c u1 u2 ≠ c u2 u3 := (mkEqRel_eq_false_iff n code c e12 e23).1 h12
  have hc13 : c u1 u2 ≠ c u3 u4 := (mkEqRel_eq_false_iff n code c e12 e34).1 h13
  have hc23 : c u2 u3 ≠ c u3 u4 := (mkEqRel_eq_false_iff n code c e23 e34).1 h23
  apply hno
  refine ⟨mkPath4 e01 e12 e23 e34
    (fun h => hn02 (congrArg Fin.val h)) (fun h => hn03 (congrArg Fin.val h))
    (fun h => hn04 (congrArg Fin.val h)) (fun h => hn13 (congrArg Fin.val h))
    (fun h => hn14 (congrArg Fin.val h)) (fun h => hn24 (congrArg Fin.val h)),
    fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact hc01 | exact hc01.symm
    | exact hc02 | exact hc02.symm
    | exact hc03 | exact hc03.symm
    | exact hc12 | exact hc12.symm
    | exact hc13 | exact hc13.symm
    | exact hc23 | exact hc23.symm

end DirectLRATBridge

section ExtensionCertEngine

/-- Binary trie storing `(order, bitmask)` tournament entries indexed by `ℕ`. -/
inductive CodeTrie where
  | empty : CodeTrie
  | node : Option (ℕ × ℕ) → CodeTrie → CodeTrie → CodeTrie

def CodeTrie.get : ℕ → CodeTrie → ℕ → Option (ℕ × ℕ)
  | _, .empty, _ => none
  | 0, _, _ => none
  | fuel + 1, .node v l r, idx =>
    if Nat.beq idx 0 then v
    else if Nat.beq (idx % 2) 0 then CodeTrie.get fuel l (idx / 2)
    else CodeTrie.get fuel r (idx / 2)

/-- Structural predicate stating that every `(m, c)` entry stored in a `CodeTrie` satisfies `P m c`. -/
def CodeTrie.AllProp (P : ℕ → ℕ → Prop) : CodeTrie → Prop
  | .empty => True
  | .node none l r => l.AllProp P ∧ r.AllProp P
  | .node (some p) l r => P p.1 p.2 ∧ l.AllProp P ∧ r.AllProp P

theorem CodeTrie.get_of_allProp {P : ℕ → ℕ → Prop} :
    ∀ (fuel : ℕ) (t : CodeTrie), t.AllProp P →
    ∀ (idx m c : ℕ), CodeTrie.get fuel t idx = some (m, c) → P m c := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _ idx m c h
    cases t <;> simp [CodeTrie.get] at h
  | succ fuel ih =>
    intro t hall idx m c h
    cases t with
    | empty => simp [CodeTrie.get] at h
    | node v l r =>
      unfold CodeTrie.get at h
      by_cases h0 : idx = 0
      · simp only [(nat_beq_eq_true idx 0).2 h0, ↓reduceIte] at h
        subst h
        exact hall.1
      · simp only [(nat_beq_eq_false idx 0).2 h0, Bool.false_eq_true, ↓reduceIte] at h
        have hlr : l.AllProp P ∧ r.AllProp P := by
          cases v with
          | none => exact hall
          | some _ => exact hall.2
        by_cases hev : idx % 2 = 0
        · simp only [(nat_beq_eq_true _ _).2 hev, ↓reduceIte] at h
          exact ih l hlr.1 (idx / 2) m c h
        · simp only [(nat_beq_eq_false _ _).2 hev, Bool.false_eq_true, ↓reduceIte] at h
          exact ih r hlr.2 (idx / 2) m c h

/-- Decision-tree certificate covering all `2 ^ n` one-vertex extensions of an `n`-vertex
tournament `g`, routing every mask either to an induced bad obstruction (`bad`) or an
isomorphism to an `(n + 1)`-vertex good representative (`good`). -/
inductive ExtCert where
  | split (bit : ℕ) (l r : ExtCert)
  | bad (obsId : ℕ) (verts : List ℕ)
  | good (goodId : ℕ) (perm : List ℕ)

def beqBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem beqBool_eq_true (a b : Bool) : beqBool a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqBool]

def checkEdgeExt (n g fm fv u v want : ℕ) : Bool :=
  let wantB := Nat.beq want 1
  if Nat.beq u v then false
  else if Nat.blt u n then
    if Nat.blt v n then beqBool (bitEdge g u v) wantB
    else if Nat.beq v n then bitAt fm u && beqBool (bitAt fv u) wantB
    else false
  else if Nat.beq u n then
    if Nat.blt v n then bitAt fm v && beqBool (!(bitAt fv v)) wantB
    else false
  else false

def checkPairsFrom (n g fm fv targetCode i u : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, v :: vs =>
    let want := (targetCode / (2 ^ (j * (j - 1) / 2 + i))) % 2
    checkEdgeExt n g fm fv u v want && checkPairsFrom n g fm fv targetCode i u (j + 1) vs

def checkAllPairs (n g fm fv targetCode : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, u :: rest =>
    checkPairsFrom n g fm fv targetCode i u (i + 1) rest &&
    checkAllPairs n g fm fv targetCode (i + 1) rest

def checkAllLt (bound : ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => Nat.blt v bound && checkAllLt bound vs

def checkEmbed (n g fm fv m targetCode : ℕ) (verts : List ℕ) : Bool :=
  Nat.beq verts.length m && checkAllLt (n + 1) verts &&
  checkAllPairs n g fm fv targetCode 0 verts

def checkExtCert (obs goodT : CodeTrie) (n g : ℕ) : ℕ → ℕ → ExtCert → Bool
  | fm, fv, .split bit l r =>
    Nat.blt bit n && !(bitAt fm bit) &&
    let p := 2 ^ bit
    checkExtCert obs goodT n g (fm + p) fv l &&
    checkExtCert obs goodT n g (fm + p) (fv + p) r
  | fm, fv, .bad oid verts =>
    match CodeTrie.get 10 obs oid with
    | none => false
    | some (m, obsCode) => checkEmbed n g fm fv m obsCode verts
  | fm, fv, .good gid perm =>
    match CodeTrie.get 10 goodT gid with
    | none => false
    | some (m, goodCode) =>
      Nat.beq m (n + 1) && checkEmbed n g fm fv (n + 1) goodCode perm

/-- Adding `2 ^ bit` when bit `bit` of `x` is `0` flips bit `bit` to `1` and leaves all other bits unchanged. -/
theorem bitAt_add_two_pow {x bit b : ℕ} (h0 : bitAt x bit = false) :
    bitAt (x + 2 ^ bit) b = if b = bit then true else bitAt x b := by
  have hx0 : (x / 2 ^ bit) % 2 = 0 := (bitAt_eq_false x bit).1 h0
  rcases lt_trichotomy b bit with hlt | rfl | hgt
  · have hne : b ≠ bit := ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    unfold bitAt
    have hpow : 2 ^ bit = 2 ^ b * 2 ^ (bit - b) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hdiv : (x + 2 ^ bit) / 2 ^ b = x / 2 ^ b + 2 ^ (bit - b) := by
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
    rw [hdiv]
    have hge1 : 1 ≤ bit - b := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge1
    rw [hr, pow_succ]
    have hmod : (x / 2 ^ b + 2 ^ r * 2) % 2 = (x / 2 ^ b) % 2 := by
      rw [Nat.mul_comm (2 ^ r) 2, Nat.add_mul_mod_self_left]
    rw [hmod]
  · simp only [↓reduceIte]
    rw [bitAt_eq_true]
    have hdiv : (x + 2 ^ b) / 2 ^ b = x / 2 ^ b + 1 := by
      have : x + 2 ^ b = x + 1 * 2 ^ b := by omega
      rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
    rw [hdiv]
    omega
  · have hne : b ≠ bit := ne_of_gt hgt
    simp only [hne, ↓reduceIte]
    unfold bitAt
    have hpow : 2 ^ b = 2 ^ bit * 2 ^ (b - bit) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    rw [hpow]
    simp only [← Nat.div_div_eq_div_mul]
    have hdiv1 : (x + 2 ^ bit) / 2 ^ bit = x / 2 ^ bit + 1 := by
      have : x + 2 ^ bit = x + 1 * 2 ^ bit := by omega
      rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos bit)]
    rw [hdiv1]
    have hge1 : 1 ≤ b - bit := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge1
    rw [hr, pow_succ]
    set y := x / 2 ^ bit
    have h1 : (y + 1) / (2 ^ r * 2) = (y + 1) / 2 / 2 ^ r := by
      rw [Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
    have h2 : y / (2 ^ r * 2) = y / 2 / 2 ^ r := by
      rw [Nat.mul_comm (2 ^ r) 2, ← Nat.div_div_eq_div_mul]
    have h3 : (y + 1) / 2 = y / 2 := by omega
    rw [h1, h2, h3]

theorem checkAllLt_sound {bound : ℕ} {L : List ℕ} (h : checkAllLt bound L = true) :
    ∀ x ∈ L, x < bound := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    unfold checkAllLt at h
    simp only [Bool.and_eq_true, nat_blt_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'

theorem checkEdgeExt_sound {n g fm fv mask u v want : ℕ}
    (hg : g < 2 ^ (n * (n - 1) / 2))
    (hagree : ∀ b, b < n → bitAt fm b = true → bitAt mask b = bitAt fv b)
    (h : checkEdgeExt n g fm fv u v want = true) :
    u ≠ v ∧ bitEdge (extCode n g mask) u v = Nat.beq want 1 := by
  unfold checkEdgeExt at h
  dsimp only at h
  by_cases huv : u = v
  · simp [(nat_beq_eq_true u v).2 huv] at h
  · simp only [(nat_beq_eq_false u v).2 huv, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨huv, ?_⟩
    by_cases hu : u < n
    · simp only [(nat_blt_eq_true u n).2 hu, ↓reduceIte] at h
      by_cases hv : v < n
      · simp only [(nat_blt_eq_true v n).2 hv, ↓reduceIte, beqBool_eq_true] at h
        rw [bitEdge_extCode_lt hu hv, h]
      · simp only [(nat_blt_eq_false v n).2 hv, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hvn : v = n
        · subst hvn
          simp only [(nat_beq_eq_true v v).2 rfl, ↓reduceIte, Bool.and_eq_true, beqBool_eq_true] at h
          rw [bitEdge_extCode_right hg hu, hagree u hu h.1, h.2]
        · simp [(nat_beq_eq_false v n).2 hvn] at h
    · simp only [(nat_blt_eq_false u n).2 hu, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hun : u = n
      · subst u
        simp only [(nat_beq_eq_true n n).2 rfl, ↓reduceIte] at h
        by_cases hv : v < n
        · simp only [(nat_blt_eq_true v n).2 hv, ↓reduceIte, Bool.and_eq_true, beqBool_eq_true] at h
          rw [bitEdge_extCode_left hg hv, hagree v hv h.1, h.2]
        · simp [(nat_blt_eq_false v n).2 hv] at h
      · simp [(nat_beq_eq_false u n).2 hun] at h

theorem checkPairsFrom_sound {n g fm fv mask targetCode : ℕ}
    (hg : g < 2 ^ (n * (n - 1) / 2))
    (hagree : ∀ b, b < n → bitAt fm b = true → bitAt mask b = bitAt fv b) :
    ∀ (i u j : ℕ) (vs : List ℕ),
      checkPairsFrom n g fm fv targetCode i u j vs = true →
      ∀ (k : ℕ) (hk : k < vs.length),
        u ≠ vs[k] ∧
        bitEdge (extCode n g mask) u vs[k] = bitAt targetCode ((j + k) * ((j + k) - 1) / 2 + i) := by
  intro i u j vs
  induction vs generalizing j with
  | nil => intro _ k hk; simp at hk
  | cons v rest ih =>
    intro h k hk
    unfold checkPairsFrom at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero =>
      simpa [bitAt] using checkEdgeExt_sound hg hagree h.1
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hres := ih (j + 1) h.2 k' hk'
      have hidx : j + 1 + k' = j + (k' + 1) := by omega
      simpa [hidx] using hres

theorem checkAllPairs_sound {n g fm fv mask targetCode : ℕ}
    (hg : g < 2 ^ (n * (n - 1) / 2))
    (hagree : ∀ b, b < n → bitAt fm b = true → bitAt mask b = bitAt fv b) :
    ∀ (base : ℕ) (verts : List ℕ),
      checkAllPairs n g fm fv targetCode base verts = true →
      ∀ (a b : ℕ) (ha : a < verts.length) (hb : b < verts.length), a < b →
        verts[a] ≠ verts[b] ∧
        bitEdge (extCode n g mask) verts[a] verts[b] =
          bitAt targetCode ((base + b) * ((base + b) - 1) / 2 + (base + a)) := by
  intro base verts
  induction verts generalizing base with
  | nil => intro _ a _ ha; simp at ha
  | cons u rest ih =>
    intro h a b ha hb hab
    unfold checkAllPairs at h
    simp only [Bool.and_eq_true] at h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hb' : b' < rest.length := by simpa using hb
        have hres := checkPairsFrom_sound hg hagree base u (base + 1) rest h.1 b' hb'
        have hidx : base + 1 + b' = base + (b' + 1) := by omega
        simpa [hidx] using hres
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have ha' : a' < rest.length := by simpa using ha
        have hb' : b' < rest.length := by simpa using hb
        have hres := ih (base + 1) h.2 a' b' ha' hb' (by omega)
        have h1 : base + 1 + a' = base + (a' + 1) := by omega
        have h2 : base + 1 + b' = base + (b' + 1) := by omega
        simpa [h1, h2] using hres

/-- If `checkEmbed n g fm fv m targetCode verts = true` and `mask` agrees with `(fm, fv)`,
then `verts` defines an injective embedding of `codeToTourney m targetCode` into
`codeToTourney (n + 1) (extCode n g mask)`. -/
theorem checkEmbed_sound {n g fm fv mask m targetCode : ℕ} {verts : List ℕ}
    (hg : g < 2 ^ (n * (n - 1) / 2))
    (hagree : ∀ b, b < n → bitAt fm b = true → bitAt mask b = bitAt fv b)
    (h : checkEmbed n g fm fv m targetCode verts = true) :
    ∃ (f : Fin m → Fin (n + 1)) (hf : Function.Injective f),
      ∀ i j : Fin m,
        ((codeToTourney (n + 1) (extCode n g mask)).pullback f hf).edge i j ↔
        (codeToTourney m targetCode).edge i j := by
  unfold checkEmbed at h
  simp only [Bool.and_eq_true, nat_beq_eq_true] at h
  rcases h with ⟨⟨hlen, hlt⟩, hpairs⟩
  have hlt_all := checkAllLt_sound hlt
  have hall := checkAllPairs_sound hg hagree 0 verts hpairs
  let f : Fin m → Fin (n + 1) := fun i =>
    ⟨verts[i.val]'(by omega), hlt_all _ (List.getElem_mem _)⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · exact (hall a.val b.val (by omega) (by omega) hlt').1 (congrArg Fin.val hab)
    · exact (hall b.val a.val (by omega) (by omega) hgt').1 (congrArg Fin.val hab.symm)
  refine ⟨f, hf_inj, fun i j => ?_⟩
  rcases lt_trichotomy i.val j.val with hlt' | heq | hgt'
  · have hedge := (hall i.val j.val (by omega) (by omega) hlt').2
    change bitEdge (extCode n g mask) (f i).val (f j).val = true ↔ bitEdge targetCode i.val j.val = true
    have hblt : Nat.blt i.val j.val = true := (nat_blt_eq_true i.val j.val).2 hlt'
    have hrhs : bitEdge targetCode i.val j.val = bitAt targetCode (j.val * (j.val - 1) / 2 + i.val) := by
      simp only [bitEdge, hblt, ↓reduceIte]
    rw [hrhs]
    dsimp only [f]
    rw [hedge]
    simp only [Nat.zero_add]
  · have hij : i = j := Fin.ext heq
    subst hij
    exact ⟨fun h => absurd h (((codeToTourney _ _).pullback f hf_inj).irrefl _),
           fun h => absurd h ((codeToTourney _ _).irrefl _)⟩
  · have hedge := (hall j.val i.val (by omega) (by omega) hgt').2
    have hne_ij : i ≠ j := fun h => by subst h; omega
    have hne_f : f i ≠ f j := fun h => hne_ij (hf_inj h)
    let T1 := codeToTourney (n + 1) (extCode n g mask)
    let T2 := codeToTourney m targetCode
    change T1.edge (f i) (f j) ↔ T2.edge i j
    rw [← T1.not_edge_iff_edge_symm hne_f.symm, ← T2.not_edge_iff_edge_symm hne_ij.symm]
    apply not_congr
    change bitEdge (extCode n g mask) (f j).val (f i).val = true ↔ bitEdge targetCode j.val i.val = true
    have hblt : Nat.blt j.val i.val = true := (nat_blt_eq_true j.val i.val).2 hgt'
    have hrhs : bitEdge targetCode j.val i.val = bitAt targetCode (i.val * (i.val - 1) / 2 + j.val) := by
      simp only [bitEdge, hblt, ↓reduceIte]
    rw [hrhs]
    dsimp only [f]
    rw [hedge]
    simp only [Nat.zero_add]

/-- **Master Soundness of `checkExtCert` (PathGood version):**
if `checkExtCert obs goodT n g 0 0 cert = true`, every obstruction in `obs` is NOT `(k, l)`-path-good,
and every entry in `goodT` lies in `goodList`, then every `(k, l)`-path-good one-vertex extension
`extCode n g mask` is isomorphic to `codeToTourney (n + 1) c` for some `c ∈ goodList`. -/
theorem extCert_sound_aux {k l n g : ℕ} {obs goodT : CodeTrie} {goodList : List ℕ}
    (hg : g < 2 ^ (n * (n - 1) / 2))
    (hobs : ∀ oid m obsCode, CodeTrie.get 10 obs oid = some (m, obsCode) →
      ¬ PathGood k l (codeToTourney m obsCode))
    (hgood : ∀ gid m goodCode, CodeTrie.get 10 goodT gid = some (m, goodCode) →
      m = n + 1 → goodCode ∈ goodList) :
    ∀ (cert : ExtCert) (fm fv mask : ℕ),
      (∀ b, bitAt fv b = true → bitAt fm b = true) →
      (∀ b, b < n → bitAt fm b = true → bitAt mask b = bitAt fv b) →
      checkExtCert obs goodT n g fm fv cert = true →
      PathGood k l (codeToTourney (n + 1) (extCode n g mask)) →
      ∃ c ∈ goodList, TourneyIso (codeToTourney (n + 1) (extCode n g mask)) (codeToTourney (n + 1) c) := by
  intro cert
  induction cert with
  | split bit leftCert rightCert ihL ihR =>
    intro fm fv mask hsub hagree hchk hpg
    unfold checkExtCert at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_blt_eq_true] at hchk
    rcases hchk with ⟨⟨hbit_lt, hfm0⟩, ⟨hL, hR⟩⟩
    have hfv0 : bitAt fv bit = false := by
      cases h : bitAt fv bit
      · rfl
      · have := hsub bit h; rw [hfm0] at this; cases this
    cases hmb : bitAt mask bit
    · apply ihL (fm + 2 ^ bit) fv mask
      · intro b hb
        rw [bitAt_add_two_pow hfm0]
        split_ifs
        · rfl
        · exact hsub b hb
      · intro b hb hfm'
        rw [bitAt_add_two_pow hfm0] at hfm'
        by_cases hbb : b = bit
        · subst hbb; rw [hmb, hfv0]
        · simp only [hbb, ↓reduceIte] at hfm'
          exact hagree b hb hfm'
      · exact hL
      · exact hpg
    · apply ihR (fm + 2 ^ bit) (fv + 2 ^ bit) mask
      · intro b hb
        rw [bitAt_add_two_pow hfv0] at hb
        rw [bitAt_add_two_pow hfm0]
        split_ifs at hb ⊢
        · rfl
        · exact hsub b hb
      · intro b hb hfm'
        rw [bitAt_add_two_pow hfm0] at hfm'
        rw [bitAt_add_two_pow hfv0]
        by_cases hbb : b = bit
        · subst hbb; simpa using hmb
        · simp only [hbb, ↓reduceIte] at hfm' ⊢
          exact hagree b hb hfm'
      · exact hR
      · exact hpg
  | bad oid verts =>
    intro fm fv mask _ hagree hchk hpg
    unfold checkExtCert at hchk
    cases hget : CodeTrie.get 10 obs oid with
    | none => rw [hget] at hchk; cases hchk
    | some p =>
      rcases p with ⟨m, obsCode⟩
      rw [hget] at hchk
      rcases checkEmbed_sound hg hagree hchk with ⟨f, hf, heq⟩
      exfalso
      apply hobs oid m obsCode hget
      rcases hpg with ⟨C, c, hc⟩
      exact ⟨C, fun u v => c (f u) (f v),
        avoidsPath_congr heq (avoidsPath_pullback _ c f hf hc)⟩
  | good gid perm =>
    intro fm fv mask _ hagree hchk _
    unfold checkExtCert at hchk
    cases hget : CodeTrie.get 10 goodT gid with
    | none => rw [hget] at hchk; cases hchk
    | some p =>
      rcases p with ⟨m, goodCode⟩
      rw [hget] at hchk
      simp only [Bool.and_eq_true, nat_beq_eq_true] at hchk
      rcases hchk with ⟨hm, hemb⟩
      rcases checkEmbed_sound hg hagree hemb with ⟨f, hf, heq⟩
      refine ⟨goodCode, hgood gid m goodCode hget hm, ?_⟩
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hf), heq⟩

theorem extCert_sound {k l n g : ℕ} {obs goodT : CodeTrie} {goodList : List ℕ}
    (hg : g < 2 ^ (n * (n - 1) / 2))
    (hobs : ∀ oid m obsCode, CodeTrie.get 10 obs oid = some (m, obsCode) →
      ¬ PathGood k l (codeToTourney m obsCode))
    (hgood : ∀ gid m goodCode, CodeTrie.get 10 goodT gid = some (m, goodCode) →
      m = n + 1 → goodCode ∈ goodList)
    (cert : ExtCert)
    (hchk : checkExtCert obs goodT n g 0 0 cert = true)
    (mask : ℕ)
    (hpg : PathGood k l (codeToTourney (n + 1) (extCode n g mask))) :
    ∃ c ∈ goodList, TourneyIso (codeToTourney (n + 1) (extCode n g mask)) (codeToTourney (n + 1) c) := by
  have h0 : ∀ b, bitAt 0 b = false := fun b => by rw [bitAt_eq_false]; simp
  exact extCert_sound_aux hg hobs hgood cert 0 0 mask
    (fun b hb => by rw [h0] at hb; cases hb)
    (fun b _ hb => by rw [h0] at hb; cases hb)
    hchk hpg

/-- **Master Induction Step for PathGood Classification:**
lifts completeness of `prevGood` at order `n` to completeness of `nextGood` at order `n + 1`. -/
theorem pathGood_step {k l n : ℕ} {prevGood nextGood : List ℕ}
    (hprev : ∀ T : Tournament n, PathGood k l T → ∃ g ∈ prevGood, TourneyIso T (codeToTourney n g))
    (hstep : ∀ g ∈ prevGood,
      g < 2 ^ (n * (n - 1) / 2) ∧
      ∀ mask : ℕ, PathGood k l (codeToTourney (n + 1) (extCode n g mask)) →
        ∃ c ∈ nextGood, TourneyIso (codeToTourney (n + 1) (extCode n g mask)) (codeToTourney (n + 1) c)) :
    ∀ T : Tournament (n + 1), PathGood k l T →
      ∃ c ∈ nextGood, TourneyIso T (codeToTourney (n + 1) c) := by
  intro T hT
  let Tpref : Tournament n := T.pullback Fin.castSucc (Fin.castSucc_injective n)
  have hTpref : PathGood k l Tpref := by
    rcases hT with ⟨C, c, hc⟩
    exact ⟨C, fun u v => c u.castSucc v.castSucc,
      avoidsPath_pullback T c Fin.castSucc (Fin.castSucc_injective n) hc⟩
  rcases hprev Tpref hTpref with ⟨g, hg_mem, e, he⟩
  rcases hstep g hg_mem with ⟨hg_lt, hg_ext⟩
  let e' : Fin (n + 1) ≃ Fin (n + 1) := extendEquivLast e
  let T' : Tournament (n + 1) := T.pullback e' e'.injective
  have hTisoT' : TourneyIso T T' := ⟨e', fun _ _ => Iff.rfl⟩
  have hT'pg : PathGood k l T' := pathGood_of_iso hTisoT' hT
  have hT'pref : ∀ u v : Fin n, T'.edge u.castSucc v.castSucc ↔ (codeToTourney n g).edge u v := by
    intro u v
    have heu : e' u.castSucc = (e u).castSucc := by
      simp [e', extendEquivLast, u.isLt]
    have hev : e' v.castSucc = (e v).castSucc := by
      simp [e', extendEquivLast, v.isLt]
    change T.edge (e' u.castSucc) (e' v.castSucc) ↔ (codeToTourney n g).edge u v
    rw [heu, hev]
    exact he u v
  rcases tourney_extend_decomp hg_lt T' hT'pref with ⟨mask, _, hmask⟩
  have hT'isoE : TourneyIso T' (codeToTourney (n + 1) (extCode n g mask)) := ⟨Equiv.refl _, hmask⟩
  have hEpg : PathGood k l (codeToTourney (n + 1) (extCode n g mask)) := pathGood_of_iso hT'isoE hT'pg
  rcases hg_ext mask hEpg with ⟨c, hc_mem, hc_iso⟩
  exact ⟨c, hc_mem, tourneyIso_trans hTisoT' (tourneyIso_trans hT'isoE hc_iso)⟩

/-- Direct embedding certificate check for proving a fixed tournament `hostCode` on `Fin n`
contains an induced copy of `obsCode` on `Fin m` (used to filter the 40 non-grid `(3,3)` classes). -/
theorem walkGood_not_of_embed {k l n m hostCode obsCode : ℕ} {verts : List ℕ}
    (hobs : ¬ WalkGood k l (codeToTourney m obsCode))
    (hhost : hostCode < 2 ^ (n * (n - 1) / 2))
    (hchk : checkEmbed n hostCode 0 0 m obsCode verts = true)
    (hsub : checkAllLt n verts = true) :
    ¬ WalkGood k l (codeToTourney n hostCode) := by
  intro hwg
  have h0 : ∀ b, bitAt 0 b = false := fun b => by rw [bitAt_eq_false]; simp
  unfold checkEmbed at hchk
  simp only [Bool.and_eq_true, nat_beq_eq_true] at hchk
  have hlt_n := checkAllLt_sound hsub
  have hlen := hchk.1.1
  let f' : Fin m → Fin n := fun i => ⟨verts[i.val]'(by omega), hlt_n _ (List.getElem_mem _)⟩
  have hall := checkAllPairs_sound (mask := 0) hhost
    (fun b _ hb => by simp [h0] at hb) 0 verts hchk.2
  have hf'_inj : Function.Injective f' := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · exact (hall a.val b.val (by omega) (by omega) hlt').1 (congrArg Fin.val hab)
    · exact (hall b.val a.val (by omega) (by omega) hgt').1 (congrArg Fin.val hab.symm)
  have heq' : ∀ i j : Fin m,
      ((codeToTourney n hostCode).pullback f' hf'_inj).edge i j ↔
      (codeToTourney m obsCode).edge i j := by
    intro i j
    rcases lt_trichotomy i.val j.val with hlt' | heq_ij | hgt'
    · have hedge := (hall i.val j.val (by omega) (by omega) hlt').2
      rw [bitEdge_extCode_lt (f' i).isLt (f' j).isLt] at hedge
      change bitEdge hostCode (f' i).val (f' j).val = true ↔ bitEdge obsCode i.val j.val = true
      have hblt : Nat.blt i.val j.val = true := (nat_blt_eq_true i.val j.val).2 hlt'
      have hrhs : bitEdge obsCode i.val j.val = bitAt obsCode (j.val * (j.val - 1) / 2 + i.val) := by
        simp only [bitEdge, hblt, ↓reduceIte]
      rw [hrhs]
      dsimp only [f']
      rw [hedge]
      simp only [Nat.zero_add]
    · have hij : i = j := Fin.ext heq_ij
      subst hij
      exact ⟨fun h => absurd h (((codeToTourney _ _).pullback f' hf'_inj).irrefl _),
             fun h => absurd h ((codeToTourney _ _).irrefl _)⟩
    · have hedge := (hall j.val i.val (by omega) (by omega) hgt').2
      rw [bitEdge_extCode_lt (f' j).isLt (f' i).isLt] at hedge
      have hne_ij : i ≠ j := fun h => by subst h; omega
      have hne_f : f' i ≠ f' j := fun h => hne_ij (hf'_inj h)
      let T1 := codeToTourney n hostCode
      let T2 := codeToTourney m obsCode
      change T1.edge (f' i) (f' j) ↔ T2.edge i j
      rw [← T1.not_edge_iff_edge_symm hne_f.symm, ← T2.not_edge_iff_edge_symm hne_ij.symm]
      apply not_congr
      change bitEdge hostCode (f' j).val (f' i).val = true ↔ bitEdge obsCode j.val i.val = true
      have hblt : Nat.blt j.val i.val = true := (nat_blt_eq_true j.val i.val).2 hgt'
      have hrhs : bitEdge obsCode j.val i.val = bitAt obsCode (i.val * (i.val - 1) / 2 + j.val) := by
        simp only [bitEdge, hblt, ↓reduceIte]
      rw [hrhs]
      dsimp only [f']
      rw [hedge]
      simp only [Nat.zero_add]
  apply hobs
  rcases hwg with ⟨C, c, hc⟩
  exact ⟨C, fun u v => c (f' u) (f' v),
    avoidsWalk_congr heq' (avoidsWalk_pullback _ c f' hf'_inj hc)⟩

end ExtensionCertEngine

section GridEmbeddingCert

def listInc : List ℕ → List ℕ → Bool
  | [], _ => false
  | _, [] => false
  | x :: xs, y :: ys => Nat.blt x y || listInc xs ys

def listNeq : List ℕ → List ℕ → Bool
  | [], [] => false
  | x :: xs, y :: ys => !(Nat.beq x y) || listNeq xs ys
  | _, _ => true

def checkCoordPoint (k d : ℕ) (p : List ℕ) : Bool :=
  Nat.beq p.length d && checkAllLt k p

def checkGridPairsFrom (code i : ℕ) (pi : List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, pj :: rest =>
    listNeq pi pj &&
    (if bitAt code (j * (j - 1) / 2 + i) then listInc pi pj else listInc pj pi) &&
    checkGridPairsFrom code i pi (j + 1) rest

def checkGridPairs (code : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, pi :: rest =>
    checkGridPairsFrom code i pi (i + 1) rest && checkGridPairs code (i + 1) rest

def checkGridPoints (k d : ℕ) : List (List ℕ) → Bool
  | [] => true
  | p :: ps => checkCoordPoint k d p && checkGridPoints k d ps

def checkGridEmb (n k d code : ℕ) (coords : List (List ℕ)) : Bool :=
  Nat.beq coords.length n && checkGridPoints k d coords && checkGridPairs code 0 coords

theorem listInc_sound : ∀ {xs ys : List ℕ} (hlen : xs.length = ys.length),
    listInc xs ys = true →
    ∃ (r : ℕ) (hr : r < xs.length), xs[r] < ys[r]'(by omega) := by
  intro xs
  induction xs with
  | nil => intro ys _ h; cases h
  | cons x xs ih =>
    intro ys hlen h
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      unfold listInc at h
      simp only [Bool.or_eq_true, nat_blt_eq_true] at h
      rcases h with hlt | hrest
      · exact ⟨0, by simp, hlt⟩
      · rcases ih (by simpa using hlen) hrest with ⟨r, hr, hlt'⟩
        exact ⟨r + 1, by simp; omega, hlt'⟩

theorem listNeq_sound : ∀ {xs ys : List ℕ}, listNeq xs ys = true → xs ≠ ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons _ _ => intro heq; cases heq
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => intro heq; cases heq
    | cons y ys =>
      unfold listNeq at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_eq_false] at h
      intro heq
      cases heq
      rcases h with hxy | hrest
      · exact hxy rfl
      · exact ih hrest rfl

theorem checkGridPoints_sound {k d : ℕ} : ∀ {L : List (List ℕ)},
    checkGridPoints k d L = true →
    ∀ p ∈ L, p.length = d ∧ ∀ x ∈ p, x < k := by
  intro L
  induction L with
  | nil => intro _ p hp; cases hp
  | cons q qs ih =>
    intro h p hp
    unfold checkGridPoints checkCoordPoint at h
    simp only [Bool.and_eq_true, nat_beq_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨h.1.1, checkAllLt_sound h.1.2⟩
    · exact ih h.2 p hp'

theorem checkGridPairsFrom_sound {code : ℕ} : ∀ (i : ℕ) (pi : List ℕ) (j : ℕ) (L : List (List ℕ)),
    checkGridPairsFrom code i pi j L = true →
    ∀ (r : ℕ) (hr : r < L.length),
      pi ≠ L[r] ∧
      (if bitAt code ((j + r) * ((j + r) - 1) / 2 + i) then listInc pi L[r] = true
       else listInc L[r] pi = true) := by
  intro i pi j L
  induction L generalizing j with
  | nil => intro _ r hr; simp at hr
  | cons pj rest ih =>
    intro h r hr
    unfold checkGridPairsFrom at h
    simp only [Bool.and_eq_true] at h
    cases r with
    | zero =>
      refine ⟨listNeq_sound h.1.1, ?_⟩
      cases hb : bitAt code (j * (j - 1) / 2 + i) <;> simp [hb] at h ⊢
      · exact h.1.2
      · exact h.1.2
    | succ r' =>
      have hr' : r' < rest.length := by simpa using hr
      have hres := ih (j + 1) h.2 r' hr'
      have hidx : j + 1 + r' = j + (r' + 1) := by omega
      simpa [hidx] using hres

theorem checkGridPairs_sound {code : ℕ} : ∀ (base : ℕ) (L : List (List ℕ)),
    checkGridPairs code base L = true →
    ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
      L[a] ≠ L[b] ∧
      (if bitAt code ((base + b) * ((base + b) - 1) / 2 + (base + a)) then listInc L[a] L[b] = true
       else listInc L[b] L[a] = true) := by
  intro base L
  induction L generalizing base with
  | nil => intro _ a _ ha; simp at ha
  | cons pi rest ih =>
    intro h a b ha hb hab
    unfold checkGridPairs at h
    simp only [Bool.and_eq_true] at h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hb' : b' < rest.length := by simpa using hb
        have hres := checkGridPairsFrom_sound base pi (base + 1) rest h.1 b' hb'
        have hidx : base + 1 + b' = base + (b' + 1) := by omega
        simpa [hidx] using hres
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have ha' : a' < rest.length := by simpa using ha
        have hb' : b' < rest.length := by simpa using hb
        have hres := ih (base + 1) h.2 a' b' ha' hb' (by omega)
        have h1 : base + 1 + a' = base + (a' + 1) := by omega
        have h2 : base + 1 + b' = base + (b' + 1) := by omega
        simpa [h1, h2] using hres

/-- Soundness of `checkGridEmb`: any accepted coordinate table proves `HasGridEmbedding`. -/
theorem hasGridEmbedding_of_checkGridEmb {n k d code : ℕ} {coords : List (List ℕ)}
    (h : checkGridEmb n k d code coords = true) :
    HasGridEmbedding (codeToTourney n code) k d := by
  unfold checkGridEmb at h
  simp only [Bool.and_eq_true, nat_beq_eq_true] at h
  rcases h with ⟨⟨hlen, hpts⟩, hpairs⟩
  have hpt := checkGridPoints_sound hpts
  have hall := checkGridPairs_sound 0 coords hpairs
  let φ : Fin n → GridPoint k d := fun u j =>
    let p := coords[u.val]'(by omega)
    have hp := hpt p (List.getElem_mem _)
    ⟨p[j.val]'(by omega), hp.2 _ (List.getElem_mem _)⟩
  refine ⟨φ, ?_, ?_⟩
  · intro u v huv
    by_contra hne
    have hneq_list : coords[u.val]'(by omega) ≠ coords[v.val]'(by omega) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (hall u.val v.val (by omega) (by omega) hlt).1
      · exact (hall v.val u.val (by omega) (by omega) hgt).1.symm
    apply hneq_list
    have hlu : (coords[u.val]'(by omega)).length = d := (hpt _ (List.getElem_mem (by omega))).1
    have hlv : (coords[v.val]'(by omega)).length = d := (hpt _ (List.getElem_mem (by omega))).1
    apply List.ext_getElem (hlu.trans hlv.symm)
    intro j hj1 hj2
    have hfj := congrArg (fun g => (g ⟨j, by omega⟩).val) huv
    simpa [φ] using hfj
  · intro u v huv
    have hne : u.val ≠ v.val := Fin.val_ne_of_ne ((codeToTourney n code).ne_of_edge huv)
    change bitEdge code u.val v.val = true at huv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hblt : Nat.blt u.val v.val = true := (nat_blt_eq_true u.val v.val).2 hlt
      simp only [bitEdge, hblt, ↓reduceIte] at huv
      have hinc := (hall u.val v.val (by omega) (by omega) hlt).2
      simp only [Nat.zero_add, huv, ↓reduceIte] at hinc
      have hlu : (coords[u.val]'(by omega)).length = d := (hpt _ (List.getElem_mem (by omega))).1
      have hlv : (coords[v.val]'(by omega)).length = d := (hpt _ (List.getElem_mem (by omega))).1
      rcases listInc_sound (hlu.trans hlv.symm) hinc with ⟨r, hr, hrlt⟩
      exact ⟨⟨r, by omega⟩, hrlt⟩
    · have h1 : Nat.blt u.val v.val = false := (nat_blt_eq_false u.val v.val).2 (by omega)
      have h2 : Nat.blt v.val u.val = true := (nat_blt_eq_true v.val u.val).2 hgt
      simp only [bitEdge, h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at huv
      have hinc := (hall v.val u.val (by omega) (by omega) hgt).2
      simp only [Nat.zero_add, huv, Bool.false_eq_true, ↓reduceIte] at hinc
      have hlu : (coords[u.val]'(by omega)).length = d := (hpt _ (List.getElem_mem (by omega))).1
      have hlv : (coords[v.val]'(by omega)).length = d := (hpt _ (List.getElem_mem (by omega))).1
      rcases listInc_sound (hlu.trans hlv.symm) hinc with ⟨r, hr, hrlt⟩
      exact ⟨⟨r, by omega⟩, hrlt⟩

end GridEmbeddingCert

section WLInvariantsAndNonIso

/-- Base-16 Weisfeiler-Leman signature of vertex `v` in `T` under colouring `col : Fin n → ℕ`. -/
def wlSigT {n : ℕ} (T : Tournament n) [DecidableRel T.edge] (col : Fin n → ℕ) (v : Fin n) : ℕ :=
  col v * 16 ^ n + ∑ u : Fin n, if T.edge v u then 16 ^ (col u) else 0

/-- Next-round WL colouring of `T`: rank of `wlSigT` among all vertices (zero sorting!). -/
def wlStepT {n : ℕ} (T : Tournament n) [DecidableRel T.edge] (col : Fin n → ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => wlSigT T col w < wlSigT T col v)).card

/-- `r`-round WL vertex colouring of `T`. -/
def wlColorT {n : ℕ} (T : Tournament n) [DecidableRel T.edge] : ℕ → Fin n → ℕ
  | 0, _ => 0
  | r + 1, v => wlStepT T (wlColorT T r) v

theorem wlColorT_iso {n : ℕ} {T₁ T₂ : Tournament n}
    [DecidableRel T₁.edge] [DecidableRel T₂.edge]
    (e : Fin n ≃ Fin n) (he : ∀ u v, T₁.edge (e u) (e v) ↔ T₂.edge u v) :
    ∀ r v, wlColorT T₁ r (e v) = wlColorT T₂ r v := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    have hsig : ∀ v, wlSigT T₁ (wlColorT T₁ r) (e v) = wlSigT T₂ (wlColorT T₂ r) v := by
      intro v
      unfold wlSigT
      rw [ih v]
      congr 1
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro u _
      rw [ih u]
      have hiff := he v u
      by_cases h : T₂.edge v u
      · simp [h, hiff.2 h]
      · simp [h, mt hiff.1 h]
    intro v
    unfold wlColorT wlStepT
    apply Finset.card_bij (fun w _ => e.symm w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hew : e (e.symm w) = w := e.apply_symm_apply w
      rw [← hsig (e.symm w), hew, ← hsig v]
      exact hw
    · intro a _ b _ hab
      exact e.symm.injective hab
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨e w, ?_, e.symm_apply_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsig w, hsig v]
      exact hw

-- Computable bitmask mirror of `wlColorT` for fast kernel `rfl` checks!
def sumRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_eq_fin_sum : ∀ (n : ℕ) (f : ℕ → ℕ),
    sumRange n f = ∑ i : Fin n, f i.val := by
  intro n f
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp [sumRange, ih]

def countRange (n : ℕ) (p : ℕ → Bool) : ℕ :=
  sumRange n (fun i => if p i then 1 else 0)

theorem countRange_eq_card_filter (n : ℕ) (p : ℕ → Bool) :
    countRange n p = (Finset.univ.filter (fun i : Fin n => p i.val = true)).card := by
  unfold countRange
  rw [sumRange_eq_fin_sum, Finset.card_filter]

def wlSigC (n code : ℕ) (col : ℕ → ℕ) (v : ℕ) : ℕ :=
  col v * 16 ^ n + sumRange n (fun u => if bitEdge code v u then 16 ^ (col u) else 0)

def wlStepC (n code : ℕ) (col : ℕ → ℕ) (v : ℕ) : ℕ :=
  countRange n (fun w => Nat.blt (wlSigC n code col w) (wlSigC n code col v))

def wlColorC (n code : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, v => wlStepC n code (wlColorC n code r) v

instance instDecidableRelCodeToTourney (n code : ℕ) :
    DecidableRel (codeToTourney n code).edge :=
  fun u v => inferInstanceAs (Decidable (bitEdge code u.val v.val = true))

theorem wlColorC_eq_wlColorT (n code : ℕ) :
    ∀ (r : ℕ) (v : Fin n), wlColorC n code r v.val = wlColorT (codeToTourney n code) r v := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    have hsig : ∀ v : Fin n,
        wlSigC n code (wlColorC n code r) v.val =
        wlSigT (codeToTourney n code) (wlColorT (codeToTourney n code) r) v := by
      intro v
      unfold wlSigC wlSigT
      rw [ih v, sumRange_eq_fin_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      rw [ih u]
      rfl
    intro v
    unfold wlColorC wlStepC wlColorT wlStepT
    rw [countRange_eq_card_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_blt_eq_true, hsig w, hsig v]

/-- Canonical 3-round WL color-multiset fingerprint (16-ary sum of `16 ^ wlSig3(v)`).
Wait: use direct count comparison of `wlColorC 3` and `wlSigC` so there is ZERO huge exponentiation! -/
def wlCountSig3 (n code target : ℕ) : ℕ :=
  let c3 := wlColorC n code 3
  countRange n (fun v => Nat.beq (wlSigC n code c3 v) target)

/-- Returns `true` if `code1` and `code2` have distinct 3-round WL signature multisets. -/
def wlDistinctGo (n code1 code2 : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let t := wlSigC n code1 (wlColorC n code1 3) k
    if !(Nat.beq (wlCountSig3 n code1 t) (wlCountSig3 n code2 t)) then true
    else wlDistinctGo n code1 code2 k

def wlDistinct (n code1 code2 : ℕ) : Bool :=
  wlDistinctGo n code1 code2 n

theorem wlDistinct_sound {n code1 code2 : ℕ} (h : wlDistinct n code1 code2 = true) :
    ¬ TourneyIso (codeToTourney n code1) (codeToTourney n code2) := by
  rintro ⟨e, he⟩
  have hcol := wlColorT_iso e he 3
  have hsig : ∀ v : Fin n,
      wlSigC n code1 (wlColorC n code1 3) (e v).val =
      wlSigC n code2 (wlColorC n code2 3) v.val := by
    intro v
    have h1 : ∀ x : Fin n, wlSigC n code1 (wlColorC n code1 3) x.val =
        wlSigT (codeToTourney n code1) (wlColorT (codeToTourney n code1) 3) x := by
      intro x
      unfold wlSigC wlSigT
      rw [wlColorC_eq_wlColorT n code1 3 x, sumRange_eq_fin_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      rw [wlColorC_eq_wlColorT n code1 3 u]
      rfl
    have h2 : ∀ x : Fin n, wlSigC n code2 (wlColorC n code2 3) x.val =
        wlSigT (codeToTourney n code2) (wlColorT (codeToTourney n code2) 3) x := by
      intro x
      unfold wlSigC wlSigT
      rw [wlColorC_eq_wlColorT n code2 3 x, sumRange_eq_fin_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      rw [wlColorC_eq_wlColorT n code2 3 u]
      rfl
    rw [h1 (e v), h2 v]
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
  have hcnt : ∀ target, wlCountSig3 n code1 target = wlCountSig3 n code2 target := by
    intro target
    unfold wlCountSig3
    rw [countRange_eq_card_filter, countRange_eq_card_filter]
    apply Finset.card_bij (fun w _ => e.symm w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_eq_true] at hw ⊢
      rw [← hsig (e.symm w), e.apply_symm_apply w]
      exact hw
    · intro a _ b _ hab; exact e.symm.injective hab
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_eq_true] at hw
      refine ⟨e w, ?_, e.symm_apply_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_eq_true]
      rw [hsig w]
      exact hw
  have hfalse : ∀ k, wlDistinctGo n code1 code2 k = false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold wlDistinctGo
      dsimp only
      rw [hcnt]
      simp [ih]
  unfold wlDistinct at h
  rw [hfalse n] at h
  cases h

/-- Color-preserving backtracking search proving `¬ TourneyIso (codeToTourney n code1) (codeToTourney n code2)`
for the rare pairs with identical 3-round WL signatures (only 4 pairs in all of `(2,4)`!). -/
def checkPrevEdges (code1 code2 idx v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, pv :: rest =>
    !(Nat.beq v pv) &&
    beqBool (bitEdge code1 pv v) (bitEdge code2 j idx) &&
    checkPrevEdges code1 code2 idx v (j + 1) rest

/-- Check if NO choice of `e(idx) ∈ {0..n-1}` extends `prefixMap = [e(0), ..., e(idx-1)]`
to a color-preserving isomorphism `codeToTourney n code1 ≃ codeToTourney n code2`. -/
def noIsoLoop (n code1 code2 : ℕ) (c1 c2 : ℕ → ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, idx, pref =>
    if Nat.beq idx n then false
    else
      -- Every `v < n` with `c1 v = c2 idx` and matching edges to `pref` must fail recursively!
      let rec tryVerts : ℕ → Bool
        | 0 => true
        | v + 1 =>
          let okV :=
            if Nat.beq (c1 v) (c2 idx) && checkPrevEdges code1 code2 idx v 0 pref then
              noIsoLoop n code1 code2 c1 c2 fuel (idx + 1) (pref ++ [v])
            else true
          okV && tryVerts v
      tryVerts n

def checkNoIso (n code1 code2 : ℕ) : Bool :=
  if wlDistinct n code1 code2 then true
  else
    let c1 := wlColorC n code1 3
    let c2 := wlColorC n code2 3
    noIsoLoop n code1 code2 c1 c2 (n + 1) 0 []

theorem checkPrevEdges_of_iso {n code1 code2 : ℕ}
    (e : Fin n ≃ Fin n)
    (he : ∀ u v, (codeToTourney n code1).edge (e u) (e v) ↔ (codeToTourney n code2).edge u v)
    (idx : Fin n) :
    ∀ (base : ℕ) (pref : List ℕ),
      (∀ (k : ℕ) (hk : k < pref.length), ∃ hlt : base + k < n, pref[k] = (e ⟨base + k, hlt⟩).val) →
      (∀ (k : ℕ), k < pref.length → base + k < idx.val) →
      checkPrevEdges code1 code2 idx.val (e idx).val base pref = true := by
  intro base pref
  induction pref generalizing base with
  | nil => intro _ _; rfl
  | cons pv rest ih =>
    intro hpref hlt_idx
    unfold checkPrevEdges
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_false, beqBool_eq_true]
    rcases hpref 0 (by simp) with ⟨hb_lt, hpv⟩
    have hb_lt_idx : base < idx.val := by simpa using hlt_idx 0 (by simp)
    have hpv_eq : pv = (e ⟨base, hb_lt⟩).val := by simpa using hpv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hpv_eq]
      intro hval
      have heq := e.injective (Fin.ext hval)
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · rw [hpv_eq]
      have hiff := he ⟨base, hb_lt⟩ idx
      change bitEdge code1 (e ⟨base, hb_lt⟩).val (e idx).val = true ↔
        bitEdge code2 base idx.val = true at hiff
      cases h1 : bitEdge code1 (e ⟨base, hb_lt⟩).val (e idx).val <;>
      cases h2 : bitEdge code2 base idx.val
      · rfl
      · exfalso; have := hiff.2 h2; rw [h1] at this; cases this
      · exfalso; have := hiff.1 h1; rw [h2] at this; cases this
      · rfl
    · apply ih (base + 1)
      · intro k hk
        rcases hpref (k + 1) (by simp; omega) with ⟨h, hget⟩
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hget⟩
      · intro k hk
        have := hlt_idx (k + 1) (by simp; omega)
        omega

theorem noIsoLoop_sound {n code1 code2 : ℕ}
    (e : Fin n ≃ Fin n)
    (he : ∀ u v, (codeToTourney n code1).edge (e u) (e v) ↔ (codeToTourney n code2).edge u v) :
    ∀ (fuel idx : ℕ) (pref : List ℕ),
      idx ≤ n →
      pref.length = idx →
      (∀ (k : ℕ) (hk : k < pref.length), ∃ hlt : k < n, pref[k] = (e ⟨k, hlt⟩).val) →
      noIsoLoop n code1 code2 (wlColorC n code1 3) (wlColorC n code2 3) fuel idx pref = true →
      False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; unfold noIsoLoop at h; cases h
  | succ fuel ih =>
    intro idx pref hidx hlen hpref hchk
    unfold noIsoLoop at hchk
    by_cases hdone : idx = n
    · simp [(nat_beq_eq_true idx n).2 hdone] at hchk
    · simp only [(nat_beq_eq_false idx n).2 hdone, Bool.false_eq_true, ↓reduceIte] at hchk
      have hidx_lt : idx < n := by omega
      let idxF : Fin n := ⟨idx, hidx_lt⟩
      let vF : Fin n := e idxF
      -- Extract the check for `v = vF.val < n` from `tryVerts n = true`.
      have htry : ∀ m, noIsoLoop.tryVerts n code1 code2 (wlColorC n code1 3) (wlColorC n code2 3)
          fuel idx pref m = true →
          ∀ v < m,
            (if Nat.beq (wlColorC n code1 3 v) (wlColorC n code2 3 idx) &&
                checkPrevEdges code1 code2 idx v 0 pref then
              noIsoLoop n code1 code2 (wlColorC n code1 3) (wlColorC n code2 3)
                fuel (idx + 1) (pref ++ [v])
             else true) = true := by
        intro m
        induction m with
        | zero => intro _ v hv; omega
        | succ m' ihm =>
          intro hm v hv
          unfold noIsoLoop.tryVerts at hm
          rw [Bool.and_eq_true] at hm
          by_cases hvm : v = m'
          · subst hvm; exact hm.1
          · exact ihm hm.2 v (by omega)
      have hv_ok := htry n hchk vF.val vF.isLt
      have hcol_eq : wlColorC n code1 3 vF.val = wlColorC n code2 3 idx := by
        rw [wlColorC_eq_wlColorT n code1 3 vF, wlColorC_eq_wlColorT n code2 3 idxF]
        exact wlColorT_iso e he 3 idxF
      have hprev_ok : checkPrevEdges code1 code2 idx vF.val 0 pref = true :=
        checkPrevEdges_of_iso e he idxF 0 pref (by simpa using hpref) (fun k hk => by show 0 + k < idx; omega)
      simp only [(nat_beq_eq_true _ _).2 hcol_eq, hprev_ok, Bool.and_self, ↓reduceIte] at hv_ok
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

theorem not_tourneyIso_of_checkNoIso {n code1 code2 : ℕ}
    (h : checkNoIso n code1 code2 = true) :
    ¬ TourneyIso (codeToTourney n code1) (codeToTourney n code2) := by
  unfold checkNoIso at h
  cases hw : wlDistinct n code1 code2
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    rintro ⟨e, he⟩
    exact noIsoLoop_sound e he (n + 1) 0 [] (Nat.zero_le n) rfl (fun k hk => by simp at hk) h
  · exact wlDistinct_sound hw

/-- Check all pairs `i < j` in a list of tournament codes are pairwise non-isomorphic. -/
def checkPairwiseFrom (n c : ℕ) : List ℕ → Bool
  | [] => true
  | c' :: rest => checkNoIso n c c' && checkPairwiseFrom n c rest

def checkPairwiseNoIso (n : ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest => checkPairwiseFrom n c rest && checkPairwiseNoIso n rest

theorem checkPairwiseFrom_sound {n c : ℕ} : ∀ {L : List ℕ},
    checkPairwiseFrom n c L = true →
    ∀ c' ∈ L, ¬ TourneyIso (codeToTourney n c) (codeToTourney n c') := by
  intro L
  induction L with
  | nil => intro _ c' hc'; cases hc'
  | cons a rest ih =>
    intro h c' hc'
    unfold checkPairwiseFrom at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hc' with rfl | hc''
    · exact not_tourneyIso_of_checkNoIso h.1
    · exact ih h.2 c' hc''

theorem pairwise_not_tourneyIso_of_check {n : ℕ} : ∀ {L : List ℕ},
    checkPairwiseNoIso n L = true →
    ∀ (i j : Fin L.length), i ≠ j →
      ¬ TourneyIso (codeToTourney n L[i.val]) (codeToTourney n L[j.val]) := by
  intro L
  induction L with
  | nil => intro _ i; exact Fin.elim0 i
  | cons a rest ih =>
    intro h i j hij
    unfold checkPairwiseNoIso at h
    simp only [Bool.and_eq_true] at h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        exact checkPairwiseFrom_sound h.1 rest[j'.val] (List.getElem_mem _)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        intro hiso
        exact checkPairwiseFrom_sound h.1 rest[i'.val] (List.getElem_mem _) (tourneyIso_symm hiso)
      | succ j' =>
        exact ih h.2 i' j' (fun heq => hij (congrArg Fin.succ heq))

/-- Fast precomputed WL signature list `[wlSigC n code c3 0, ..., wlSigC n code c3 (n-1)]`. -/
def wlSigListGo (n code : ℕ) (c3 : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => wlSigC n code c3 k :: wlSigListGo n code c3 k

def wlSigList (n code : ℕ) : List ℕ :=
  wlSigListGo n code (wlColorC n code 3) n

def listCountEq (target : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if Nat.beq x target then 1 else 0) + listCountEq target xs

theorem listCountEq_wlSigListGo (n code target : ℕ) (c3 : ℕ → ℕ) :
    ∀ k, listCountEq target (wlSigListGo n code c3 k) =
      countRange k (fun v => Nat.beq (wlSigC n code c3 v) target) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [wlSigListGo, listCountEq, countRange, sumRange, ih, Nat.add_comm]

def sigListsDiff (s1 s2 : List ℕ) : List ℕ → Bool
  | [] => false
  | t :: ts => !(Nat.beq (listCountEq t s1) (listCountEq t s2)) || sigListsDiff s1 s2 ts

theorem sigListsDiff_sound {n code1 code2 : ℕ} :
    ∀ ts, sigListsDiff (wlSigList n code1) (wlSigList n code2) ts = true →
      ∃ t, wlCountSig3 n code1 t ≠ wlCountSig3 n code2 t := by
  intro ts
  induction ts with
  | nil => intro h; cases h
  | cons t rest ih =>
    intro h
    unfold sigListsDiff at h
    simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_eq_false] at h
    rcases h with hne | hrest
    · refine ⟨t, ?_⟩
      unfold wlCountSig3
      simpa [wlSigList, listCountEq_wlSigListGo] using hne
    · exact ih hrest

theorem not_tourneyIso_of_sigListsDiff {n code1 code2 : ℕ}
    (h : sigListsDiff (wlSigList n code1) (wlSigList n code2) (wlSigList n code1) = true) :
    ¬ TourneyIso (codeToTourney n code1) (codeToTourney n code2) := by
  rcases sigListsDiff_sound _ h with ⟨target, hne⟩
  rintro ⟨e, he⟩
  have hcol := wlColorT_iso e he 3
  have hsig : ∀ v : Fin n,
      wlSigC n code1 (wlColorC n code1 3) (e v).val =
      wlSigC n code2 (wlColorC n code2 3) v.val := by
    intro v
    have h1 : ∀ x : Fin n, wlSigC n code1 (wlColorC n code1 3) x.val =
        wlSigT (codeToTourney n code1) (wlColorT (codeToTourney n code1) 3) x := by
      intro x
      unfold wlSigC wlSigT
      rw [wlColorC_eq_wlColorT n code1 3 x, sumRange_eq_fin_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro u _; rw [wlColorC_eq_wlColorT n code1 3 u]; rfl
    have h2 : ∀ x : Fin n, wlSigC n code2 (wlColorC n code2 3) x.val =
        wlSigT (codeToTourney n code2) (wlColorT (codeToTourney n code2) 3) x := by
      intro x
      unfold wlSigC wlSigT
      rw [wlColorC_eq_wlColorT n code2 3 x, sumRange_eq_fin_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro u _; rw [wlColorC_eq_wlColorT n code2 3 u]; rfl
    rw [h1 (e v), h2 v]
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
  apply hne
  unfold wlCountSig3
  rw [countRange_eq_card_filter, countRange_eq_card_filter]
  apply Finset.card_bij (fun w _ => e.symm w)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_eq_true] at hw ⊢
    rw [← hsig (e.symm w), e.apply_symm_apply w]
    exact hw
  · intro a _ b _ hab; exact e.symm.injective hab
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_eq_true] at hw
    refine ⟨e w, ?_, e.symm_apply_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, nat_beq_eq_true]
    rw [hsig w]
    exact hw

def checkNoIsoPre (n : ℕ) (p1 p2 : ℕ × List ℕ) : Bool :=
  if sigListsDiff p1.2 p2.2 p1.2 then true
  else
    let c1 := wlColorC n p1.1 3
    let c2 := wlColorC n p2.1 3
    noIsoLoop n p1.1 p2.1 c1 c2 (n + 1) 0 []

def checkPairwiseFromPre (n : ℕ) (p : ℕ × List ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | q :: rest => checkNoIsoPre n p q && checkPairwiseFromPre n p rest

def checkPairwisePre (n : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | p :: rest => checkPairwiseFromPre n p rest && checkPairwisePre n rest

/-- Fast pairwise non-isomorphism checker: precomputes 3-round WL signatures ONCE per tournament. -/
def checkPairwiseNoIsoFast (n : ℕ) (L : List ℕ) : Bool :=
  checkPairwisePre n (L.map (fun c => (c, wlSigList n c)))

theorem checkNoIsoPre_sound {n code1 code2 : ℕ}
    (h : checkNoIsoPre n (code1, wlSigList n code1) (code2, wlSigList n code2) = true) :
    ¬ TourneyIso (codeToTourney n code1) (codeToTourney n code2) := by
  unfold checkNoIsoPre at h
  dsimp only at h
  cases hs : sigListsDiff (wlSigList n code1) (wlSigList n code2) (wlSigList n code1)
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    rintro ⟨e, he⟩
    exact noIsoLoop_sound e he (n + 1) 0 [] (Nat.zero_le n) rfl (fun k hk => by simp at hk) h
  · exact not_tourneyIso_of_sigListsDiff hs

theorem checkPairwiseFromPre_sound {n c : ℕ} : ∀ {L : List ℕ},
    checkPairwiseFromPre n (c, wlSigList n c) (L.map (fun x => (x, wlSigList n x))) = true →
    ∀ c' ∈ L, ¬ TourneyIso (codeToTourney n c) (codeToTourney n c') := by
  intro L
  induction L with
  | nil => intro _ c' hc'; cases hc'
  | cons a rest ih =>
    intro h c' hc'
    simp only [List.map_cons, checkPairwiseFromPre, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hc' with rfl | hc''
    · exact checkNoIsoPre_sound h.1
    · exact ih h.2 c' hc''

theorem pairwise_not_tourneyIso_of_checkFast {n : ℕ} : ∀ {L : List ℕ},
    checkPairwiseNoIsoFast n L = true →
    ∀ (i j : Fin L.length), i ≠ j →
      ¬ TourneyIso (codeToTourney n L[i.val]) (codeToTourney n L[j.val]) := by
  intro L
  unfold checkPairwiseNoIsoFast
  induction L with
  | nil => intro _ i; exact Fin.elim0 i
  | cons a rest ih =>
    intro h i j hij
    simp only [List.map_cons, checkPairwisePre, Bool.and_eq_true] at h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
        exact checkPairwiseFromPre_sound h.1 rest[j'.val] (List.getElem_mem _)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        intro hiso
        exact checkPairwiseFromPre_sound h.1 rest[i'.val] (List.getElem_mem _) (tourneyIso_symm hiso)
      | succ j' =>
        exact ih h.2 i' j' (fun heq => hij (congrArg Fin.succ heq))

end WLInvariantsAndNonIso

end TournamentEdgeColor.MaxLean
