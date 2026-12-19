/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Flashes and Rainbows in Edge-Coloured Tournaments — Challenge Statements

Standalone, Mathlib-only specification of all main theorems proved unconditionally in
`TournamentEdgeColor` (`Solution.lean`), settling Girão, Illingworth, Michel, Savery,
and Scott (Combinatorica 44, 2024), Conjectures 1.7 and 5.3 for `(2, 4)` and `(3, 3)`:

- `t_walk(2, 4) = t_path(2, 4) = 8` (`thm_t_2_4_unconditional`)
- `t_walk(3, 3) = t_path(3, 3) = 9` (`thm_t_3_3_unconditional`)
- General lexicographic grid construction: for all `k, l >= 1` an avoiding tournament on
  `k^(l-1)` vertices exists, for walks and for paths (the order lower bound behind
  `t(k, l) >= k^(l-1)`; the corresponding inequality for the `sSup`-defined `t_walk`/`t_path` additionally needs the admissible orders to be bounded, which is formalized only in the exact cases)
- Colour-Reduction / grid-embedding equivalence (`bounded_palette_iff_gridEmbedding`)
- Colour Reduction implies Conjecture 1.7 (`cr_implies_conj_1_7`)
- Complete walk-good = grid-embeddable classification and exact isomorphism-class counts
  for `(2, 3)`, `(2, 4)`, and `(3, 3)` (`prop_grid_classification_unconditional`)
- Exact small thresholds `t(k, 1) = 1`, `t(1, l) = 1`, `t(k, 2) = k`, `t(2, 3) = 4`.

Parameter convention: `(k, l)` denotes `(forbidden monochromatic length, forbidden rainbow length)`,
matching Girão et al.'s `(\ell, k)` via `(k_Lean, l_Lean) = (\ell, k)`.

Every definition is a pure expression (zero `by` tactic blocks in any `def`).
-/

@[expose] public section

namespace TournamentEdgeColor

/-- A tournament on vertex set `Fin n`: an irreflexive, asymmetric, complete directed graph. -/
structure Tournament (n : ℕ) where
  edge : Fin n → Fin n → Prop
  irrefl : ∀ u, ¬ edge u u
  asym : ∀ u v, edge u v → ¬ edge v u
  complete : ∀ u v, u ≠ v → edge u v ∨ edge v u

/-- A directed walk of length `m` (having `m + 1` vertices and `m` directed edges) in `T`. -/
structure DirWalk {n : ℕ} (T : Tournament n) (m : ℕ) where
  vert : Fin (m + 1) → Fin n
  step : ∀ i : Fin m, T.edge (vert i.castSucc) (vert i.succ)

/-- A directed path of length `m` in `T`: a directed walk with pairwise distinct vertices. -/
structure DirPath {n : ℕ} (T : Tournament n) (m : ℕ) extends DirWalk T m where
  inj : Function.Injective vert

/-- `T` with edge colouring `c` contains a monochromatic directed walk of length `k`
(a `k`-flash). -/
def HasMonoWalk {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) (k : ℕ) : Prop :=
  ∃ (w : DirWalk T k) (col : C), ∀ i : Fin k, c (w.vert i.castSucc) (w.vert i.succ) = col

/-- `T` with edge colouring `c` contains a monochromatic directed path of length `k`. -/
def HasMonoPath {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) (k : ℕ) : Prop :=
  ∃ (p : DirPath T k) (col : C), ∀ i : Fin k, c (p.vert i.castSucc) (p.vert i.succ) = col

/-- `T` with edge colouring `c` contains a rainbow directed walk of length `l`
(an `l`-rainbow): all `l` arcs along the walk receive pairwise distinct colours. -/
def HasRainbowWalk {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) (l : ℕ) : Prop :=
  ∃ w : DirWalk T l,
    ∀ i j : Fin l, i ≠ j → c (w.vert i.castSucc) (w.vert i.succ) ≠ c (w.vert j.castSucc) (w.vert j.succ)

/-- `T` with edge colouring `c` contains a rainbow directed path of length `l`. -/
def HasRainbowPath {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) (l : ℕ) : Prop :=
  ∃ p : DirPath T l,
    ∀ i j : Fin l, i ≠ j → c (p.vert i.castSucc) (p.vert i.succ) ≠ c (p.vert j.castSucc) (p.vert j.succ)

/-- `(T, c)` avoids monochromatic directed walks of length `k` and rainbow directed walks
of length `l` (Girão et al. Conjecture 1.7). -/
def AvoidsWalk (k l : ℕ) {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) : Prop :=
  ¬ HasMonoWalk T c k ∧ ¬ HasRainbowWalk T c l

/-- `(T, c)` avoids monochromatic directed paths of length `k` and rainbow directed paths
of length `l` (Girão et al. Conjecture 5.3). -/
def AvoidsPath (k l : ℕ) {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) : Prop :=
  ¬ HasMonoPath T c k ∧ ¬ HasRainbowPath T c l

/-- There exists an `n`-vertex tournament and an edge colouring (with arbitrary colour set)
avoiding monochromatic directed walks of length `k` and rainbow directed walks of length `l`. -/
def ExistsAvoidingWalk (n k l : ℕ) : Prop :=
  ∃ (T : Tournament n) (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k l T c

/-- There exists an `n`-vertex tournament and an edge colouring avoiding monochromatic directed
paths of length `k` and rainbow directed paths of length `l`. -/
def ExistsAvoidingPath (n k l : ℕ) : Prop :=
  ∃ (T : Tournament n) (C : Type) (c : Fin n → Fin n → C), AvoidsPath k l T c

/-- `M` is the exact walk threshold `t_walk(k, l)`. -/
def IsExactWalkThreshold (k l M : ℕ) : Prop :=
  ExistsAvoidingWalk M k l ∧ ¬ ExistsAvoidingWalk (M + 1) k l

/-- `M` is the exact path threshold `t_path(k, l)`. -/
def IsExactPathThreshold (k l M : ℕ) : Prop :=
  ExistsAvoidingPath M k l ∧ ¬ ExistsAvoidingPath (M + 1) k l

/-- The exact walk threshold function `t_walk(k, l)` (supremum of orders of avoiding tournaments). -/
noncomputable def t_walk (k l : ℕ) : ℕ :=
  sSup { n : ℕ | ExistsAvoidingWalk n k l }

/-- The exact path threshold function `t_path(k, l)` (supremum of orders of avoiding tournaments). -/
noncomputable def t_path (k l : ℕ) : ℕ :=
  sSup { n : ℕ | ExistsAvoidingPath n k l }

/-- A grid point in `[k]^d = (Fin k)^d`. -/
abbrev GridPoint (k d : ℕ) := Fin d → Fin k

/-- An injective placement `φ : Fin n → [k]^d` of the vertices of `T` such that every directed
arc strictly increases at least one coordinate. -/
def IsGridEmbedding {n : ℕ} (T : Tournament n) (k d : ℕ) (φ : Fin n → GridPoint k d) : Prop :=
  Function.Injective φ ∧ ∀ u v : Fin n, T.edge u v → ∃ j : Fin d, (φ u j).val < (φ v j).val

/-- `T` embeds as a subtournament of a grid tournament on `[k]^d`. -/
def HasGridEmbedding {n : ℕ} (T : Tournament n) (k d : ℕ) : Prop :=
  ∃ φ : Fin n → GridPoint k d, IsGridEmbedding T k d φ

/-- An extremal grid tournament on `k ^ d` vertices. -/
def IsGridTournament {n : ℕ} (T : Tournament n) (k d : ℕ) : Prop :=
  n = k ^ d ∧ HasGridEmbedding T k d

/-- The Colour-Reduction property at `(k, l)`. -/
def ColorReductionHolds (k l : ℕ) : Prop :=
  ∀ {n : ℕ} (T : Tournament n),
    (∃ (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k l T c) →
    ∃ c' : Fin n → Fin n → Fin (l - 1), AvoidsWalk k l T c'

/-- General lexicographic grid construction for walks: an avoiding tournament on `k^(l-1)`
vertices exists (an order lower bound; it does not by itself bound the `sSup` `t_walk`). -/
theorem lexGrid_lower_bound {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ExistsAvoidingWalk (k ^ (l - 1)) k l := sorry

/-- General lexicographic grid construction for paths: an avoiding tournament on `k^(l-1)`
vertices exists (an order lower bound; it does not by itself bound the `sSup` `t_path`). -/
theorem lexGrid_lower_bound_path {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ExistsAvoidingPath (k ^ (l - 1)) k l := sorry

/-- Bounded-palette walk avoidance is equivalent to grid embeddability in `[k]^d`. -/
theorem bounded_palette_iff_gridEmbedding {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (T : Tournament n) :
    (∃ c : Fin n → Fin n → Fin d, AvoidsWalk k (d + 1) T c) ↔ HasGridEmbedding T k d := sorry

/-- Colour Reduction at `(k, l)` implies Girão et al. Conjecture 1.7 (`t_walk(k, l) = k^(l-1)`). -/
theorem cr_implies_conj_1_7 {k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hCR : ColorReductionHolds k l) :
    IsExactWalkThreshold k l (k ^ (l - 1)) ∧ t_walk k l = k ^ (l - 1) := sorry

/-- Exact boundary threshold `t_walk(k, 1) = t_path(k, 1) = 1`. -/
theorem exact_k_1 {k : ℕ} (hk : 1 ≤ k) :
    IsExactWalkThreshold k 1 1 ∧ IsExactPathThreshold k 1 1 ∧
      t_walk k 1 = 1 ∧ t_path k 1 = 1 := sorry

/-- Exact boundary threshold `t_walk(1, l) = t_path(1, l) = 1`. -/
theorem exact_1_l {l : ℕ} (hl : 1 ≤ l) :
    IsExactWalkThreshold 1 l 1 ∧ IsExactPathThreshold 1 l 1 ∧
      t_walk 1 l = 1 ∧ t_path 1 l = 1 := sorry

/-- Exact `l = 2` law `t_walk(k, 2) = t_path(k, 2) = k`. -/
theorem exact_k_2 {k : ℕ} (hk : 1 ≤ k) :
    IsExactWalkThreshold k 2 k ∧ IsExactPathThreshold k 2 k ∧
      t_walk k 2 = k ∧ t_path k 2 = k := sorry

/-- Exact `(2, 3)` threshold `t_walk(2, 3) = t_path(2, 3) = 4`. -/
theorem exact_2_3 :
    IsExactWalkThreshold 2 3 4 ∧ IsExactPathThreshold 2 3 4 ∧
      t_walk 2 3 = 4 ∧ t_path 2 3 = 4 := sorry

namespace MaxLean

/-- Tournament isomorphism on `Fin n`. -/
def TourneyIso {n : ℕ} (T₁ T₂ : Tournament n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ u v : Fin n, T₁.edge (e u) (e v) ↔ T₂.edge u v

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

/-- `T` is `(k, l)`-walk-good. -/
def WalkGood (k l : ℕ) {n : ℕ} (T : Tournament n) : Prop :=
  ∃ (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k l T c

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

/-- Lift an isomorphism-invariant predicate `P` on `Tournament n` to `TourneyClass n`. -/
def ClassPred {n : ℕ} (P : Tournament n → Prop)
    (hP : ∀ {T₁ T₂}, TourneyIso T₁ T₂ → (P T₁ ↔ P T₂)) : TourneyClass n → Prop :=
  Quotient.lift P (fun _ _ h => propext (hP h))

/-- Number of isomorphism classes of `(k, l)`-walk-good tournaments on `Fin n`. -/
noncomputable def walkGoodClassCount (k l n : ℕ) : ℕ :=
  Nat.card { q : TourneyClass n // ClassPred (WalkGood k l) (fun h => walkGood_iff_of_iso h) q }

/-- **Theorem 1 (Unconditional):** `t_walk(2, 4) = t_path(2, 4) = 8`. -/
theorem thm_t_2_4_unconditional :
    IsExactWalkThreshold 2 4 8 ∧ IsExactPathThreshold 2 4 8 ∧
      t_walk 2 4 = 8 ∧ t_path 2 4 = 8 := sorry

/-- **Theorem 2 (Unconditional):** `t_walk(3, 3) = t_path(3, 3) = 9`. -/
theorem thm_t_3_3_unconditional :
    IsExactWalkThreshold 3 3 9 ∧ IsExactPathThreshold 3 3 9 ∧
      t_walk 3 3 = 9 ∧ t_path 3 3 = 9 := sorry

/-- Extremal `(2, 4)` grid-tournament characterization at `n = 8`. -/
theorem extremal_walkGood_iff_isGridTournament_2_4 (T : Tournament 8) :
    WalkGood 2 4 T ↔ IsGridTournament T 2 3 := sorry

/-- Extremal `(3, 3)` grid-tournament characterization at `n = 9`. -/
theorem extremal_walkGood_iff_isGridTournament_3_3 (T : Tournament 9) :
    WalkGood 3 3 T ↔ IsGridTournament T 3 2 := sorry

/-- Colour Reduction holds unconditionally for `(2, 3)`, `(2, 4)`, and `(3, 3)`. -/
theorem colorReduction_23_24_33 :
    ColorReductionHolds 2 3 ∧ ColorReductionHolds 2 4 ∧ ColorReductionHolds 3 3 := sorry

/-- **Proposition 6 (Unconditional):** Complete walk-good = grid-embeddable classification
and exact isomorphism-class counts for `(2, 3)`, `(2, 4)`, and `(3, 3)`. -/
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
    (∀ T : Tournament 9, WalkGood 3 3 T ↔ IsGridTournament T 3 2) := sorry

end MaxLean

end TournamentEdgeColor
