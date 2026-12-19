/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.Defs
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic

/-!
# General Grid-Tournament Lower Bound, Colour-Reduction Equivalence & Unconditional Exact Thresholds

Proves unconditionally (pure Lean 4 kernel, zero `native_decide`, standard 3 axioms only):

1. **Grid Embeddings & General Lexicographic Lower Bound (`∀ k ≥ 1, l ≥ 1`)**:
   - `GridPoint k d := Fin d → Fin k`, `IsGridEmbedding`, `HasGridEmbedding`, `IsGridTournament`.
   - `gridEmbedding_avoidsWalk_fin` (for positive dimensions `d ≥ 1`): any tournament embedding into
     `[k]^d` (every arc strictly increasing at least one coordinate) admits a `Fin d`-edge-colouring
     avoiding monochromatic walks of length `k` and rainbow walks of length `d + 1`.
   - `gridEmbedding_avoidsWalk` (for all `k ≥ 1, d ≥ 0`): extends this to `d = 0` (relevant at
     `l = 1`, where a one-vertex tournament embeds into `[k]^0` and cannot take a total colouring
     into `Fin 0`), using an arbitrary inhabited palette (`PUnit` at `d = 0`, `Fin d` for `d ≥ 1`).
   - `lexGrid k d`: the transitive lexicographic tournament on `k ^ d` vertices (`[k]^d`),
     proving `lexGrid_lower_bound : ∀ k ≥ 1, l ≥ 1, ExistsAvoidingWalk (k ^ (l - 1)) k l`
     (and `lexGrid_lower_bound_path`), yielding avoiding tournaments of orders `8` at `(2, 4)`,
     `9` at `(3, 3)`, `4` at `(2, 3)`, `k` at `(k, 2)` and `2` at `(2, 2)` for walks and paths
     alike. These are order lower bounds; an inequality for the `sSup`-defined `t_walk`/`t_path`
     also needs boundedness, which is formalized only in the exact cases below.
2. **Colour-Reduction ↔ Grid-Embedding Equivalence & Open CR**:
   - `bounded_palette_iff_gridEmbedding`: for `k ≥ 1, d ≥ 1`, a tournament admits a
     `Fin d`-colouring avoiding monochromatic `k`-walks (equivalently avoiding `(k, d + 1)` walks)
     **if and only if** it embeds into the grid `[k]^d` (proved via the longest-incoming-walk
     height map `v ↦ (h_0(v), ..., h_{d-1}(v))`).
   - `bounded_palette_card_le`: any tournament with a `Fin d`-colouring avoiding `k`-flashes has
     at most `k ^ d` vertices (`n ≤ k ^ d`).
   - `cr_implies_conj_1_7`: the Colour-Reduction Conjecture at `(k, l)` implies Girão et al.'s
     Conjecture 1.7 (`t_walk k l = k ^ (l - 1)`).
3. **Unconditional Exact Small Thresholds (Walks and Paths Simultaneously)**:
   - `exact_k_1`: `t_walk(k, 1) = t_path(k, 1) = 1` (`∀ k ≥ 1`).
   - `exact_1_l`: `t_walk(1, l) = t_path(1, l) = 1` (`∀ l ≥ 1`).
   - `exact_k_2`: `t_walk(k, 2) = t_path(k, 2) = k` (`∀ k ≥ 1`, via Rédei's Hamiltonian path theorem).
   - `exact_2_3`: `t_walk(2, 3) = t_path(2, 3) = 4` (elementary proof via a Hamiltonian path on
     5 vertices).
-/

@[expose] public section

namespace TournamentEdgeColor

section GridEmbeddings

/-- A grid point in `[k]^d = (Fin k)^d`. -/
abbrev GridPoint (k d : ℕ) := Fin d → Fin k

/-- An injective placement `φ : Fin n → [k]^d` of the vertices of `T` such that every directed
arc strictly increases at least one coordinate. -/
def IsGridEmbedding {n : ℕ} (T : Tournament n) (k d : ℕ) (φ : Fin n → GridPoint k d) : Prop :=
  Function.Injective φ ∧ ∀ u v : Fin n, T.edge u v → ∃ j : Fin d, (φ u j).val < (φ v j).val

/-- `T` embeds as a subtournament of a grid tournament on `[k]^d`. -/
def HasGridEmbedding {n : ℕ} (T : Tournament n) (k d : ℕ) : Prop :=
  ∃ φ : Fin n → GridPoint k d, IsGridEmbedding T k d φ

/-- An extremal grid tournament on `k ^ d` vertices: a tournament on `[k]^d` whose arcs each
strictly increase at least one coordinate. -/
def IsGridTournament {n : ℕ} (T : Tournament n) (k d : ℕ) : Prop :=
  n = k ^ d ∧ HasGridEmbedding T k d

/-- Any tournament embedding into `[k]^d` has at most `k ^ d` vertices. -/
theorem gridEmbedding_card_le {n k d : ℕ} {T : Tournament n}
    (h : HasGridEmbedding T k d) : n ≤ k ^ d := by
  rcases h with ⟨φ, hφ_inj, _⟩
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simpa [Fintype.card_fin] using hcard

/-- Any `Fin d`-edge-colouring automatically avoids rainbow directed walks of length `d + 1`
(by Pigeonhole Principle). -/
theorem not_hasRainbowWalk_of_fin {n d : ℕ} (T : Tournament n) (c : Fin n → Fin n → Fin d) :
    ¬ HasRainbowWalk T c (d + 1) := by
  rintro ⟨w, hrb⟩
  have hlt : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (d + 1) => c (w.vert i.castSucc) (w.vert i.succ)) hlt with ⟨i, j, hij, heq⟩
  exact hrb i j hij heq

/-- Every tournament with a grid embedding into `[k]^d` (`d ≥ 1`) admits a `Fin d`-colouring
avoiding monochromatic walks of length `k` and rainbow walks of length `d + 1`. -/
theorem gridEmbedding_avoidsWalk_fin {n k d : ℕ} (hd : 1 ≤ d) {T : Tournament n}
    (h : HasGridEmbedding T k d) :
    ∃ c : Fin n → Fin n → Fin d, AvoidsWalk k (d + 1) T c := by
  classical
  rcases h with ⟨φ, _, hinc⟩
  let c : Fin n → Fin n → Fin d := fun u v =>
    if huv : T.edge u v then Classical.choose (hinc u v huv) else ⟨0, hd⟩
  have hc_inc : ∀ u v : Fin n, T.edge u v → (φ u (c u v)).val < (φ v (c u v)).val := by
    intro u v huv
    simp only [c, huv, ↓reduceDIte]
    exact Classical.choose_spec (hinc u v huv)
  refine ⟨c, ?_, not_hasRainbowWalk_of_fin T c⟩
  -- No monochromatic walk of length `k`: along colour `col`, coordinate `col` strictly increases
  -- across `k + 1` vertices inside `Fin k`, impossible by Pigeonhole Principle.
  rintro ⟨w, col, hcol⟩
  have hstrict : StrictMono (fun i : Fin (k + 1) => (φ (w.vert i) col).val) := by
    intro a b hab
    have hstep : ∀ m : ℕ, (hm : m < k) →
        (φ (w.vert ⟨m, by omega⟩) col).val < (φ (w.vert ⟨m + 1, by omega⟩) col).val := by
      intro m hm
      have hedge := w.step ⟨m, hm⟩
      have hcm := hcol ⟨m, hm⟩
      have hlt := hc_inc _ _ hedge
      rw [hcm] at hlt
      simpa [Fin.castSucc, Fin.succ] using hlt
    have hlt_nat : ∀ {x y : ℕ} (hx : x < k + 1) (hy : y < k + 1), x < y →
        (φ (w.vert ⟨x, hx⟩) col).val < (φ (w.vert ⟨y, hy⟩) col).val := by
      intro x y hx hy hxy
      induction y with
      | zero => omega
      | succ r ih =>
        by_cases hxr : x = r
        · subst hxr
          exact hstep x (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hstep r (by omega))
    exact hlt_nat a.isLt b.isLt hab
  have hinj : Function.Injective (fun i : Fin (k + 1) => φ (w.vert i) col) := by
    intro a b hab
    exact hstrict.injective (congrArg Fin.val hab)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Every tournament with a grid embedding into `[k]^d` (for ALL `k ≥ 1, d ≥ 0`) admits an
edge colouring avoiding monochromatic walks of length `k` and rainbow walks of length `d + 1`. -/
theorem gridEmbedding_avoidsWalk {n k d : ℕ} (hk : 1 ≤ k) {T : Tournament n}
    (h : HasGridEmbedding T k d) :
    ∃ (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k (d + 1) T c := by
  by_cases hd : 1 ≤ d
  · rcases gridEmbedding_avoidsWalk_fin hd h with ⟨c, hc⟩
    exact ⟨Fin d, c, hc⟩
  · have hd0 : d = 0 := by omega
    subst hd0
    have hn1 : n ≤ 1 := by simpa using gridEmbedding_card_le h
    refine ⟨PUnit, fun _ _ => PUnit.unit, ?_, ?_⟩
    · rintro ⟨w, _, _⟩
      have hedge := w.step ⟨0, hk⟩
      exact T.ne_of_edge hedge (Fin.ext (by omega))
    · rintro ⟨w, _⟩
      have hedge := w.step ⟨0, Nat.zero_lt_one⟩
      exact T.ne_of_edge hedge (Fin.ext (by omega))

end GridEmbeddings

section LexicographicGrid

/-- Strict lexicographic order on `[k]^d`: `x < y` iff at the least coordinate where `x` and `y`
differ, `x j < y j`. -/
def lexLt {k d : ℕ} (x y : GridPoint k d) : Prop :=
  ∃ j : Fin d, (∀ i : Fin d, i < j → x i = y i) ∧ (x j).val < (y j).val

theorem lexLt_irrefl {k d : ℕ} (x : GridPoint k d) : ¬ lexLt x x := by
  rintro ⟨j, _, hlt⟩
  exact lt_irrefl _ hlt

theorem lexLt_asym {k d : ℕ} {x y : GridPoint k d} (hxy : lexLt x y) : ¬ lexLt y x := by
  rintro ⟨j₂, hpref₂, hlt₂⟩
  rcases hxy with ⟨j₁, hpref₁, hlt₁⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := hpref₂ j₁ hlt
    rw [this] at hlt₁
    exact lt_irrefl _ hlt₁
  · exact lt_asymm hlt₁ hlt₂
  · have := hpref₁ j₂ hgt
    rw [this] at hlt₂
    exact lt_irrefl _ hlt₂

theorem lexLt_trans {k d : ℕ} {x y z : GridPoint k d}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  rcases hxy with ⟨j₁, hpref₁, hlt₁⟩
  rcases hyz with ⟨j₂, hpref₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₁, fun i hi => (hpref₁ i hi).trans (hpref₂ i (lt_trans hi hlt)), ?_⟩
    rw [← hpref₂ j₁ hlt]
    exact hlt₁
  · exact ⟨j₁, fun i hi => (hpref₁ i hi).trans (hpref₂ i hi), lt_trans hlt₁ hlt₂⟩
  · refine ⟨j₂, fun i hi => (hpref₁ i (lt_trans hi hgt)).trans (hpref₂ i hi), ?_⟩
    rw [hpref₁ j₂ hgt]
    exact hlt₂

theorem lexLt_complete {k d : ℕ} {x y : GridPoint k d} (hne : x ≠ y) :
    lexLt x y ∨ lexLt y x := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter (fun i => x i ≠ y i)
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext i
    by_contra hdi
    have hmem : i ∈ S := by simp [S, hdi]
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  let j : Fin d := S.min' hSne
  have hj_ne : x j ≠ y j := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
  have hpref : ∀ i : Fin d, i < j → x i = y i := by
    intro i hi
    by_contra hdi
    have hle := Finset.min'_le S i (by simp [S, hdi])
    exact not_lt_of_ge hle hi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
  · exact Or.inl ⟨j, hpref, hlt⟩
  · exact Or.inr ⟨j, fun i hi => (hpref i hi).symm, hgt⟩

/-- Canonical bijection `Fin (k ^ d) ≃ GridPoint k d`. -/
noncomputable def gridEquiv (k d : ℕ) : Fin (k ^ d) ≃ GridPoint k d :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])).symm

/-- **The Lexicographic Grid Tournament on `k ^ d` vertices:** vertex `u` beats `v` iff
`gridEquiv k d u` is lexicographically smaller than `gridEquiv k d v`. -/
noncomputable def lexGrid (k d : ℕ) : Tournament (k ^ d) where
  edge u v := lexLt (gridEquiv k d u) (gridEquiv k d v)
  irrefl _ := lexLt_irrefl _
  asym _ _ := lexLt_asym
  complete _ _ huv := lexLt_complete (fun h => huv ((gridEquiv k d).injective h))

/-- `lexGrid k d` is transitive. -/
theorem lexGrid_transitive (k d : ℕ) {u v w : Fin (k ^ d)}
    (huv : (lexGrid k d).edge u v) (hvw : (lexGrid k d).edge v w) :
    (lexGrid k d).edge u w :=
  lexLt_trans huv hvw

/-- `lexGrid k d` is an extremal grid tournament on `[k]^d`. -/
theorem lexGrid_isGridTournament (k d : ℕ) : IsGridTournament (lexGrid k d) k d := by
  refine ⟨rfl, gridEquiv k d, (gridEquiv k d).injective, fun u v huv => ?_⟩
  rcases huv with ⟨j, _, hlt⟩
  exact ⟨j, hlt⟩

/-- **General Unconditional Lexicographic Lower Bound (Walks):**
for all `k ≥ 1, l ≥ 1`, there exists an edge-coloured tournament on `k ^ (l - 1)` vertices
avoiding both monochromatic directed walks of length `k` and rainbow directed walks of length `l`. -/
theorem lexGrid_lower_bound {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ExistsAvoidingWalk (k ^ (l - 1)) k l := by
  have hl_eq : l - 1 + 1 = l := by omega
  rcases gridEmbedding_avoidsWalk hk (lexGrid_isGridTournament k (l - 1)).2 with ⟨C, c, hc⟩
  rw [hl_eq] at hc
  exact ⟨lexGrid k (l - 1), C, c, hc⟩

/-- **General Unconditional Lexicographic Lower Bound (Paths):**
for all `k ≥ 1, l ≥ 1`, `ExistsAvoidingPath (k ^ (l - 1)) k l`. -/
theorem lexGrid_lower_bound_path {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ExistsAvoidingPath (k ^ (l - 1)) k l :=
  existsAvoidingWalk_implies_existsAvoidingPath (lexGrid_lower_bound hk hl)

/-- Avoiding tournaments of order `8` at `(2, 4)` for walks and paths (via `[2]^3`). -/
theorem lower_bound_2_4 : ExistsAvoidingWalk 8 2 4 ∧ ExistsAvoidingPath 8 2 4 := by
  have h := lexGrid_lower_bound (k := 2) (l := 4) (by omega) (by omega)
  norm_num at h
  exact ⟨h, existsAvoidingWalk_implies_existsAvoidingPath h⟩

/-- Avoiding tournaments of order `9` at `(3, 3)` for walks and paths (via `[3]^2`). -/
theorem lower_bound_3_3 : ExistsAvoidingWalk 9 3 3 ∧ ExistsAvoidingPath 9 3 3 := by
  have h := lexGrid_lower_bound (k := 3) (l := 3) (by omega) (by omega)
  norm_num at h
  exact ⟨h, existsAvoidingWalk_implies_existsAvoidingPath h⟩

/-- Avoiding tournaments of order `4` at `(2, 3)` for walks and paths (via `[2]^2`). -/
theorem lower_bound_2_3 : ExistsAvoidingWalk 4 2 3 ∧ ExistsAvoidingPath 4 2 3 := by
  have h := lexGrid_lower_bound (k := 2) (l := 3) (by omega) (by omega)
  norm_num at h
  exact ⟨h, existsAvoidingWalk_implies_existsAvoidingPath h⟩

/-- Avoiding tournaments of order `k` at `(k, 2)` for walks and paths (`∀ k ≥ 1`). -/
theorem lower_bound_k_2 {k : ℕ} (hk : 1 ≤ k) :
    ExistsAvoidingWalk k k 2 ∧ ExistsAvoidingPath k k 2 := by
  have h := lexGrid_lower_bound (k := k) (l := 2) hk (by omega)
  simpa using And.intro h (existsAvoidingWalk_implies_existsAvoidingPath h)

/-- Avoiding tournaments of order `2` at `(2, 2)` for walks and paths. -/
theorem lower_bound_2_2 : ExistsAvoidingWalk 2 2 2 ∧ ExistsAvoidingPath 2 2 2 :=
  lower_bound_k_2 (by omega)

end LexicographicGrid

section ColorReductionAndGridEquivalence

/-- Append a single arc `u → v` to the end of a directed walk of length `m` ending at `u`. -/
def DirWalk.snoc {n m : ℕ} {T : Tournament n} (w : DirWalk T m) (v : Fin n)
    (hedge : T.edge (w.vert ⟨m, Nat.lt_succ_self m⟩) v) : DirWalk T (m + 1) where
  vert i := if h : i.val < m + 1 then w.vert ⟨i.val, h⟩ else v
  step i := by
    by_cases hlt : i.val < m
    · have h1 : i.castSucc.val < m + 1 := by simp [Fin.castSucc]; omega
      have h2 : i.succ.val < m + 1 := by simp [Fin.succ]; omega
      simp only [h1, h2, ↓reduceDIte]
      exact w.step ⟨i.val, hlt⟩
    · have hi : i.val = m := by omega
      have h1 : i.castSucc.val < m + 1 := by simp [Fin.castSucc]; omega
      have h2 : ¬ i.succ.val < m + 1 := by simp [Fin.succ]; omega
      simp only [h1, h2, ↓reduceDIte]
      have hidx : (⟨i.castSucc.val, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
        ext; simp [Fin.castSucc, hi]
      rw [hidx]
      exact hedge

/-- **Height-Map Theorem:**
if a `Fin d`-edge-colouring of `T` has no monochromatic directed walk of length `k` (`k ≥ 1`),
then the longest-incoming-walk height map `v ↦ (h_0(v), ..., h_{d-1}(v))` is a grid embedding
of `T` into `[k]^d`. -/
theorem hasGridEmbedding_of_fin_no_monoWalk {n k d : ℕ} (hk : 1 ≤ k)
    {T : Tournament n} (c : Fin n → Fin n → Fin d) (hno : ¬ HasMonoWalk T c k) :
    HasGridEmbedding T k d := by
  classical
  -- Set of lengths `m < k` of monochromatic `col`-walks ending at `v`.
  let L (col : Fin d) (v : Fin n) : Finset (Fin k) :=
    Finset.univ.filter fun m : Fin k =>
      ∃ w : DirWalk T m.val,
        w.vert ⟨m.val, Nat.lt_succ_self m.val⟩ = v ∧
        ∀ i : Fin m.val, c (w.vert i.castSucc) (w.vert i.succ) = col
  have hLne : ∀ (col : Fin d) (v : Fin n), (L col v).Nonempty := by
    intro col v
    refine ⟨⟨0, hk⟩, ?_⟩
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨fun _ => v, fun i => Fin.elim0 i⟩, rfl, fun i => Fin.elim0 i⟩
  let φ : Fin n → GridPoint k d := fun v col => (L col v).max' (hLne col v)
  have hinc : ∀ u v : Fin n, T.edge u v → (φ u (c u v)).val < (φ v (c u v)).val := by
    intro u v huv
    let col := c u v
    have hmem_u : φ u col ∈ L col u := Finset.max'_mem (L col u) (hLne col u)
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_u
    set m : ℕ := (φ u col).val
    rcases hmem_u with ⟨w, hwend, hwcol⟩
    have hedge_end : T.edge (w.vert ⟨m, Nat.lt_succ_self m⟩) v := by
      simpa [hwend] using huv
    let w' : DirWalk T (m + 1) := w.snoc v hedge_end
    have hw'_col : ∀ i : Fin (m + 1), c (w'.vert i.castSucc) (w'.vert i.succ) = col := by
      intro i
      by_cases hlt : i.val < m
      · have h1 : i.castSucc.val < m + 1 := by simp [Fin.castSucc]; omega
        have h2 : i.succ.val < m + 1 := by simp [Fin.succ]; omega
        simp only [w', DirWalk.snoc, h1, h2, ↓reduceDIte]
        exact hwcol ⟨i.val, hlt⟩
      · have hi : i.val = m := by omega
        have h1 : i.castSucc.val < m + 1 := by simp [Fin.castSucc]; omega
        have h2 : ¬ i.succ.val < m + 1 := by simp [Fin.succ]; omega
        simp only [w', DirWalk.snoc, h1, h2, ↓reduceDIte]
        have hidx : (⟨i.castSucc.val, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
          ext; simp [Fin.castSucc, hi]
        rw [hidx, hwend]
    have hm1_lt : m + 1 < k := by
      have hm_lt : m < k := (φ u col).isLt
      by_contra hge
      have hmk : m + 1 = k := by omega
      apply hno
      let wk : DirWalk T k :=
        { vert := fun i => w'.vert ⟨i.val, by omega⟩
          step := fun i => by
            have hs := w'.step ⟨i.val, by omega⟩
            have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc = ⟨i.castSucc.val, by omega⟩ := by
              ext; simp [Fin.castSucc]
            have h2 : (⟨i.val, by omega⟩ : Fin (m + 1)).succ = ⟨i.succ.val, by omega⟩ := by
              ext; simp [Fin.succ]
            rwa [h1, h2] at hs }
      refine ⟨wk, col, fun i => ?_⟩
      have hc := hw'_col ⟨i.val, by omega⟩
      have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc = ⟨i.castSucc.val, by omega⟩ := by
        ext; simp [Fin.castSucc]
      have h2 : (⟨i.val, by omega⟩ : Fin (m + 1)).succ = ⟨i.succ.val, by omega⟩ := by
        ext; simp [Fin.succ]
      rwa [h1, h2] at hc
    have hmem_v : (⟨m + 1, hm1_lt⟩ : Fin k) ∈ L col v := by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨w', ?_, hw'_col⟩
      have hnotlt : ¬ (m + 1 < m + 1) := lt_irrefl _
      simp only [w', DirWalk.snoc, hnotlt, ↓reduceDIte]
    have hle : (⟨m + 1, hm1_lt⟩ : Fin k) ≤ φ v col := Finset.le_max' (L col v) _ hmem_v
    exact Nat.lt_of_succ_le hle
  refine ⟨φ, ?_, fun u v huv => ⟨c u v, hinc u v huv⟩⟩
  intro u v huv
  by_contra hne
  rcases T.complete u v hne with h1 | h2
  · have hlt := hinc u v h1
    rw [huv] at hlt
    exact lt_irrefl _ hlt
  · have hlt := hinc v u h2
    rw [huv] at hlt
    exact lt_irrefl _ hlt

/-- **Exact Colour-Reduction ↔ Grid-Embedding Equivalence:**
for all `k ≥ 1, d ≥ 1`, a tournament `T` admits a `Fin d`-edge-colouring avoiding monochromatic
`k`-walks and rainbow `(d + 1)`-walks **if and only if** `T` embeds into the grid `[k]^d`. -/
theorem bounded_palette_iff_gridEmbedding {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (T : Tournament n) :
    (∃ c : Fin n → Fin n → Fin d, AvoidsWalk k (d + 1) T c) ↔ HasGridEmbedding T k d :=
  ⟨fun ⟨c, hc⟩ => hasGridEmbedding_of_fin_no_monoWalk hk c hc.1,
   gridEmbedding_avoidsWalk_fin hd⟩

/-- **Bounded-Palette Order Bound (`n ≤ k ^ d`):**
any `n`-vertex tournament admitting a `Fin d`-colouring with no monochromatic `k`-walk
satisfies `n ≤ k ^ d`. -/
theorem bounded_palette_card_le {n k d : ℕ} (hk : 1 ≤ k)
    (T : Tournament n) (c : Fin n → Fin n → Fin d) (hno : ¬ HasMonoWalk T c k) :
    n ≤ k ^ d :=
  gridEmbedding_card_le (hasGridEmbedding_of_fin_no_monoWalk hk c hno)

/-- The **Colour-Reduction Conjecture (CR)** at `(k, l)` (open in general; checked by
exhaustive computer search for `(2, 3)`, `(2, 4)`, `(3, 3)`): every tournament admitting a `(k, l)`-walk-avoiding
edge colouring over an arbitrary palette admits one using at most `l - 1` colours. -/
def ColorReductionHolds (k l : ℕ) : Prop :=
  ∀ {n : ℕ} (T : Tournament n),
    (∃ (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k l T c) →
    ∃ c' : Fin n → Fin n → Fin (l - 1), AvoidsWalk k l T c'

/-- **CR implies Conjecture 1.7:**
if Colour Reduction holds at `(k, l)` (`k ≥ 1, l ≥ 2`), then `t_walk(k, l) = k ^ (l - 1)`. -/
theorem cr_implies_conj_1_7 {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hCR : ColorReductionHolds k l) :
    IsExactWalkThreshold k l (k ^ (l - 1)) ∧ t_walk k l = k ^ (l - 1) := by
  have hlow : ExistsAvoidingWalk (k ^ (l - 1)) k l := lexGrid_lower_bound hk (by omega)
  have hup : ¬ ExistsAvoidingWalk (k ^ (l - 1) + 1) k l := by
    rintro ⟨T, C, c, hc⟩
    rcases hCR T ⟨C, c, hc⟩ with ⟨c', hc'⟩
    have hle := bounded_palette_card_le hk T c' hc'.1
    omega
  exact ⟨⟨hlow, hup⟩, t_walk_eq_of_isExact ⟨hlow, hup⟩⟩

end ColorReductionAndGridEquivalence

section ExactSmallThresholds

/-- No 2-vertex coloured tournament avoids rainbow 1-paths. -/
theorem not_existsAvoidingPath_2_k_1 (k : ℕ) : ¬ ExistsAvoidingPath 2 k 1 := by
  rintro ⟨T, C, c, _, hno⟩
  apply hno
  rcases T.complete ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) with h01 | h10
  · refine ⟨⟨⟨fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun i => ?_⟩, ?_⟩, ?_⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; simpa [Fin.castSucc, Fin.succ] using h01
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro i j hij; exact absurd (Fin.ext (by omega)) hij
  · refine ⟨⟨⟨fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun i => ?_⟩, ?_⟩, ?_⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; simpa [Fin.castSucc, Fin.succ] using h10
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro i j hij; exact absurd (Fin.ext (by omega)) hij

/-- No 2-vertex coloured tournament avoids monochromatic 1-paths. -/
theorem not_existsAvoidingPath_2_1_l (l : ℕ) : ¬ ExistsAvoidingPath 2 1 l := by
  rintro ⟨T, C, c, hno, _⟩
  apply hno
  rcases T.complete ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) with h01 | h10
  · refine ⟨⟨⟨fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun i => ?_⟩, ?_⟩,
      c ⟨0, by omega⟩ ⟨1, by omega⟩, fun i => ?_⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; simpa [Fin.castSucc, Fin.succ] using h01
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; rfl
  · refine ⟨⟨⟨fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun i => ?_⟩, ?_⟩,
      c ⟨1, by omega⟩ ⟨0, by omega⟩, fun i => ?_⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; simpa [Fin.castSucc, Fin.succ] using h10
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi; rfl

/-- **Exact Base Case `t_walk(k, 1) = t_path(k, 1) = 1`** (`∀ k ≥ 1`). -/
theorem exact_k_1 {k : ℕ} (hk : 1 ≤ k) :
    IsExactWalkThreshold k 1 1 ∧ IsExactPathThreshold k 1 1 ∧
      t_walk k 1 = 1 ∧ t_path k 1 = 1 := by
  have hlow : ExistsAvoidingWalk 1 k 1 := by
    simpa using lexGrid_lower_bound hk (l := 1) le_rfl
  exact exact_both_of_walk_lower_path_upper hlow (not_existsAvoidingPath_2_k_1 k)

/-- **Exact Base Case `t_walk(1, l) = t_path(1, l) = 1`** (`∀ l ≥ 1`). -/
theorem exact_1_l {l : ℕ} (hl : 1 ≤ l) :
    IsExactWalkThreshold 1 l 1 ∧ IsExactPathThreshold 1 l 1 ∧
      t_walk 1 l = 1 ∧ t_path 1 l = 1 := by
  have hlow : ExistsAvoidingWalk 1 1 l := by
    simpa using lexGrid_lower_bound (k := 1) le_rfl hl
  exact exact_both_of_walk_lower_path_upper hlow (not_existsAvoidingPath_2_1_l l)

/-- **Exact `l = 2` Upper Bound (via Rédei's Theorem):** every edge-coloured tournament on
`k + 1` vertices (`k ≥ 1`) contains a monochromatic directed `k`-path or a rainbow directed
`2`-path. -/
theorem not_existsAvoidingPath_k_2 {k : ℕ} (hk : 1 ≤ k) :
    ¬ ExistsAvoidingPath (k + 1) k 2 := by
  rintro ⟨T, C, c, hnomono, hnorain⟩
  rcases exists_hamiltonian_path (by omega : 1 ≤ k + 1) T with ⟨p⟩
  -- `p : DirPath T k` (since `k + 1 - 1 = k`).
  have hp_len : k + 1 - 1 = k := by omega
  by_cases hadj : ∀ i : ℕ, (hi : i + 1 < k) →
      c (p.vert ⟨i, by omega⟩) (p.vert ⟨i + 1, by omega⟩) =
      c (p.vert ⟨i + 1, by omega⟩) (p.vert ⟨i + 2, by omega⟩)
  · apply hnomono
    rw [hasMonoPath_iff_adj hk]
    exact ⟨p, hadj⟩
  · push Not at hadj
    rcases hadj with ⟨i, hi, hne⟩
    apply hnorain
    -- Extract the 2-edge subpath `p.vert i → p.vert (i + 1) → p.vert (i + 2)`.
    let q : DirPath T 2 :=
      { vert := fun j => p.vert ⟨i + j.val, by omega⟩
        step := fun j => by
          have hs := p.step ⟨i + j.val, by omega⟩
          have h1 : (⟨i + j.val, by omega⟩ : Fin k).castSucc = ⟨i + j.castSucc.val, by omega⟩ := by
            ext; simp [Fin.castSucc]
          have h2 : (⟨i + j.val, by omega⟩ : Fin k).succ = ⟨i + j.succ.val, by omega⟩ := by
            ext; simp [Fin.succ]; omega
          rwa [h1, h2] at hs
        inj := fun a b hab => by
          have := congrArg Fin.val (p.inj hab)
          dsimp only at this
          exact Fin.ext (by omega) }
    refine ⟨q, fun a b hab => ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · simpa [q, Fin.castSucc, Fin.succ] using hne
    · simpa [q, Fin.castSucc, Fin.succ] using hne.symm
    · exact absurd rfl hab

/-- **Exact Law `t_walk(k, 2) = t_path(k, 2) = k`** for ALL `k ≥ 1` (100% unconditional!). -/
theorem exact_k_2 {k : ℕ} (hk : 1 ≤ k) :
    IsExactWalkThreshold k 2 k ∧ IsExactPathThreshold k 2 k ∧
      t_walk k 2 = k ∧ t_path k 2 = k :=
  exact_both_of_walk_lower_path_upper (lower_bound_k_2 hk).1 (not_existsAvoidingPath_k_2 hk)

/-- Helper: construct a `DirPath T 2` from three distinct vertices `x → y → z`. -/
def mkPath2 {n : ℕ} {T : Tournament n} {x y z : Fin n}
    (hxy : T.edge x y) (hyz : T.edge y z) (hxz : x ≠ z) : DirPath T 2 where
  vert i :=
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  step i := by
    fin_cases i
    · exact hxy
    · exact hyz
  inj := by
    have hxy_ne : x ≠ y := T.ne_of_edge hxy
    have hyz_ne : y ≠ z := T.ne_of_edge hyz
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | exact absurd hab hxy_ne
      | exact absurd hab hxz
      | exact absurd hab hyz_ne
      | exact absurd hab.symm hxy_ne
      | exact absurd hab.symm hxz
      | exact absurd hab.symm hyz_ne

/-- Helper: construct a `DirPath T 3` from four pairwise distinct vertices `a → b → d → e`. -/
def mkPath3 {n : ℕ} {T : Tournament n} {a b d e : Fin n}
    (hab : T.edge a b) (hbd : T.edge b d) (hde : T.edge d e)
    (had : a ≠ d) (hae : a ≠ e) (hbe : b ≠ e) : DirPath T 3 where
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
  inj := by
    have hab_ne : a ≠ b := T.ne_of_edge hab
    have hbd_ne : b ≠ d := T.ne_of_edge hbd
    have hde_ne : d ≠ e := T.ne_of_edge hde
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij hab_ne
      | exact absurd hij had
      | exact absurd hij hae
      | exact absurd hij hbd_ne
      | exact absurd hij hbe
      | exact absurd hij hde_ne
      | exact absurd hij.symm hab_ne
      | exact absurd hij.symm had
      | exact absurd hij.symm hae
      | exact absurd hij.symm hbd_ne
      | exact absurd hij.symm hbe
      | exact absurd hij.symm hde_ne

/-- **Unconditional Upper Bound `t_path(2, 3) ≤ 4`:** every edge-coloured 5-vertex tournament
contains a monochromatic directed 2-path or a rainbow directed 3-path.
(Pure elementary proof via a Rédei Hamiltonian path `v₀ → v₁ → v₂ → v₃ → v₄`.) -/
theorem not_existsAvoidingPath_5_2_3 : ¬ ExistsAvoidingPath 5 2 3 := by
  rintro ⟨T, C, c, hnomono, hnorain⟩
  -- Rule 1: in any directed 2-path `x → y → z`, consecutive colours differ.
  have rule2 : ∀ {x y z : Fin 5}, T.edge x y → T.edge y z → x ≠ z → c x y ≠ c y z := by
    intro x y z hxy hyz hxz heq
    apply hnomono
    refine ⟨mkPath2 hxy hyz hxz, c x y, fun i => ?_⟩
    fin_cases i
    · rfl
    · exact heq.symm
  -- Rule 2: in any directed 3-path `a → b → d → e`, outer colours coincide: `c a b = c d e`.
  have rule3 : ∀ {a b d e : Fin 5}, T.edge a b → T.edge b d → T.edge d e →
      a ≠ d → a ≠ e → b ≠ e → c a b = c d e := by
    intro a b d e hab hbd hde had hae hbe
    by_contra hne
    have h1 : c a b ≠ c b d := rule2 hab hbd had
    have h2 : c b d ≠ c d e := rule2 hbd hde hbe
    apply hnorain
    refine ⟨mkPath3 hab hbd hde had hae hbe, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h1
    · exact hne
    · exact h1.symm
    · exact absurd rfl hij
    · exact h2
    · exact Ne.symm hne
    · exact h2.symm
    · exact absurd rfl hij
  -- Take a Hamiltonian path `v₀ → v₁ → v₂ → v₃ → v₄` of `T`.
  rcases exists_hamiltonian_path (by omega : 1 ≤ 5) T with ⟨p⟩
  let v₀ := p.vert 0
  let v₁ := p.vert 1
  let v₂ := p.vert 2
  let v₃ := p.vert 3
  let v₄ := p.vert 4
  have hne : ∀ i j : Fin 5, i ≠ j → p.vert i ≠ p.vert j := fun i j hij h => hij (p.inj h)
  have e01 : T.edge v₀ v₁ := p.step 0
  have e12 : T.edge v₁ v₂ := p.step 1
  have e23 : T.edge v₂ v₃ := p.step 2
  have e34 : T.edge v₃ v₄ := p.step 3
  -- Alternating colours `A, B, A, B` along the Hamiltonian path.
  have hAB : c v₀ v₁ ≠ c v₁ v₂ := rule2 e01 e12 (hne 0 2 (by decide))
  have hc23 : c v₀ v₁ = c v₂ v₃ :=
    rule3 e01 e12 e23 (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide))
  have hc34 : c v₁ v₂ = c v₃ v₄ :=
    rule3 e12 e23 e34 (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide))
  -- Step 1: `v₃ → v₁` (else `v₀ → v₁ → v₃ → v₄` forces `c v₀ v₁ = c v₃ v₄ = c v₁ v₂`).
  have e31 : T.edge v₃ v₁ := by
    rcases T.complete v₁ v₃ (hne 1 3 (by decide)) with e13 | e31
    · have h := rule3 e01 e13 e34 (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 1 4 (by decide))
      exact absurd (h.trans hc34.symm) hAB
    · exact e31
  have hCA : c v₃ v₁ ≠ c v₀ v₁ := by
    rw [hc23]
    exact (rule2 e23 e31 (hne 2 1 (by decide))).symm
  have hCB : c v₃ v₁ ≠ c v₁ v₂ := rule2 e31 e12 (hne 3 2 (by decide))
  -- Step 2: `v₂ → v₀` (else `v₀ → v₂ → v₃ → v₁` and `v₀ → v₂ → v₃ → v₄` force `c v₃ v₁ = c v₃ v₄`).
  have e20 : T.edge v₂ v₀ := by
    rcases T.complete v₀ v₂ (hne 0 2 (by decide)) with e02 | e20
    · have h1 := rule3 e02 e23 e31 (hne 0 3 (by decide)) (hne 0 1 (by decide)) (hne 2 1 (by decide))
      have h2 := rule3 e02 e23 e34 (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide))
      exact absurd (h1.symm.trans (h2.trans hc34.symm)) hCB
    · exact e20
  -- Step 3: `v₄ → v₂` (else `v₃ → v₁ → v₂ → v₄` and `v₀ → v₁ → v₂ → v₄` force `c v₃ v₁ = c v₀ v₁`).
  have e42 : T.edge v₄ v₂ := by
    rcases T.complete v₂ v₄ (hne 2 4 (by decide)) with e24 | e42
    · have h1 := rule3 e31 e12 e24 (hne 3 2 (by decide)) (hne 3 4 (by decide)) (hne 1 4 (by decide))
      have h2 := rule3 e01 e12 e24 (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 1 4 (by decide))
      exact absurd (h1.trans h2.symm) hCA
    · exact e42
  -- Final contradiction: `v₄ → v₂ → v₀ → v₁` gives `c v₄ v₂ = c v₀ v₁`, while
  -- `v₄ → v₂ → v₃ → v₁` gives `c v₄ v₂ = c v₃ v₁`.
  have hf1 := rule3 e42 e20 e01 (hne 4 0 (by decide)) (hne 4 1 (by decide)) (hne 2 1 (by decide))
  have hf2 := rule3 e42 e23 e31 (hne 4 3 (by decide)) (hne 4 1 (by decide)) (hne 2 1 (by decide))
  exact hCA (hf2.symm.trans hf1)

/-- **Exact Law `t_walk(2, 3) = t_path(2, 3) = 4`** (100% unconditional!). -/
theorem exact_2_3 :
    IsExactWalkThreshold 2 3 4 ∧ IsExactPathThreshold 2 3 4 ∧
      t_walk 2 3 = 4 ∧ t_path 2 3 = 4 :=
  exact_both_of_walk_lower_path_upper lower_bound_2_3.1 not_existsAvoidingPath_5_2_3

end ExactSmallThresholds

end TournamentEdgeColor
