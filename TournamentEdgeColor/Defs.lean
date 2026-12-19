/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic

/-!
# Faithful Definitions & Structural Theorems for Edge-Coloured Tournaments

Formalizes tournaments, directed walks and paths, monochromatic and rainbow avoidance,
and the exact threshold functions `t_walk(k, l)` (Girão–Illingworth–Michel–Savery–Scott,
Combinatorica 44 (2024), Conjecture 1.7) and `t_path(k, l)` (Conjecture 5.3).

**Parameter convention:**
Throughout `TournamentEdgeColor`, the ordered pair `(k, l)` means:
- `k`: forbidden monochromatic directed walk/path length (number of edges);
- `l`: forbidden rainbow directed walk/path length (number of edges).

Thus `t_walk k l = t_path k l = k ^ (l - 1)` is the conjectured value, matching
Girão et al.'s `t(ℓ, k) = ℓ^(k - 1)` with `(ℓ, k) = (k, l)`:
- `t(2, 4) = 2^3 = 8` (no monochromatic 2-path/walk, no rainbow 4-path/walk),
- `t(3, 3) = 3^2 = 9` (no monochromatic 3-path/walk, no rainbow 3-path/walk),
- `t(2, 3) = 2^2 = 4`, `t(k, 2) = k`.

## Contents
1. `Tournament`, `DirWalk`, `DirPath`, `HasMonoWalk`, `HasMonoPath`, `HasRainbowWalk`,
   `HasRainbowPath`, `AvoidsWalk`, `AvoidsPath`.
2. Path-vs-Walk hierarchy (`avoidsWalk_implies_avoidsPath`, `existsAvoidingWalk_implies_existsAvoidingPath`).
3. Induced subtournament downward closure (`avoidsWalk_pullback`, `avoidsPath_pullback`,
   `existsAvoidingWalk_of_le`, `existsAvoidingPath_of_le`, isomorphism invariance).
4. Finite-colour reductions (`existsAvoidingWalk_iff_fin_edges`, `existsAvoidingPath_iff_fin_edges`,
   `existsAvoidingWalk_iff_fin_sq`, `existsAvoidingPath_iff_fin_sq`).
5. Exact threshold characterizations (`IsExactWalkThreshold`, `IsExactPathThreshold`,
   `t_walk`, `t_path`, and the simultaneous Walk+Path sandwich `exact_both_of_walk_lower_path_upper`).
6. Rédei's Hamiltonian path theorem (`exists_hamiltonian_path`), the Stearns / Erdős–Moser
   transitive subtournament theorem (`exists_transitive_subtournament`, `exists_TT4_of_ge_8`),
   and the `n ≥ 10` degree-based `TT_4 + (0→4, 0→5, 4→5)` decomposition (`exists_TT4_and_out2_of_ge_10`).
-/

@[expose] public section

namespace TournamentEdgeColor

section TournamentDefs

/-- A tournament on vertex set `Fin n`: an irreflexive, asymmetric, complete directed graph. -/
structure Tournament (n : ℕ) where
  edge : Fin n → Fin n → Prop
  irrefl : ∀ u, ¬ edge u u
  asym : ∀ u v, edge u v → ¬ edge v u
  complete : ∀ u v, u ≠ v → edge u v ∨ edge v u

theorem Tournament.total {n : ℕ} (T : Tournament n) (u v : Fin n) (h : u ≠ v) :
    (T.edge u v ∧ ¬ T.edge v u) ∨ (T.edge v u ∧ ¬ T.edge u v) := by
  rcases T.complete u v h with huv | hvu
  · exact Or.inl ⟨huv, T.asym u v huv⟩
  · exact Or.inr ⟨hvu, T.asym v u hvu⟩

theorem Tournament.ne_of_edge {n : ℕ} (T : Tournament n) {u v : Fin n} (h : T.edge u v) :
    u ≠ v := by
  rintro rfl
  exact T.irrefl u h

theorem Tournament.not_edge_iff_edge_symm {n : ℕ} (T : Tournament n) {u v : Fin n} (h : u ≠ v) :
    ¬ T.edge u v ↔ T.edge v u := by
  constructor
  · intro hnot
    rcases T.complete u v h with huv | hvu
    · exact absurd huv hnot
    · exact hvu
  · intro hvu
    exact T.asym v u hvu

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

theorem hasMonoPath_implies_hasMonoWalk {n k : ℕ} {C : Type*}
    {T : Tournament n} {c : Fin n → Fin n → C}
    (h : HasMonoPath T c k) : HasMonoWalk T c k := by
  rcases h with ⟨p, col, hcol⟩
  exact ⟨p.toDirWalk, col, hcol⟩

theorem hasRainbowPath_implies_hasRainbowWalk {n l : ℕ} {C : Type*}
    {T : Tournament n} {c : Fin n → Fin n → C}
    (h : HasRainbowPath T c l) : HasRainbowWalk T c l := by
  rcases h with ⟨p, hrb⟩
  exact ⟨p.toDirWalk, hrb⟩

/-- Avoiding `(k, l)` for walks implies avoiding `(k, l)` for paths. -/
theorem avoidsWalk_implies_avoidsPath {n k l : ℕ} {C : Type*}
    {T : Tournament n} {c : Fin n → Fin n → C}
    (h : AvoidsWalk k l T c) : AvoidsPath k l T c :=
  ⟨fun hm => h.1 (hasMonoPath_implies_hasMonoWalk hm),
   fun hr => h.2 (hasRainbowPath_implies_hasRainbowWalk hr)⟩

/-- Adjacent-arc characterization of monochromatic walks for `k ≥ 1`. -/
theorem hasMonoWalk_iff_adj {n k : ℕ} {C : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c : Fin n → Fin n → C) :
    HasMonoWalk T c k ↔
      ∃ w : DirWalk T k, ∀ i : ℕ, (hi : i + 1 < k) →
        c (w.vert ⟨i, by omega⟩) (w.vert ⟨i + 1, by omega⟩) =
        c (w.vert ⟨i + 1, by omega⟩) (w.vert ⟨i + 2, by omega⟩) := by
  constructor
  · rintro ⟨w, col, hcol⟩
    refine ⟨w, fun i hi => ?_⟩
    have h1 := hcol ⟨i, by omega⟩
    have h2 := hcol ⟨i + 1, hi⟩
    simpa [Fin.castSucc, Fin.succ] using h1.trans h2.symm
  · rintro ⟨w, hadj⟩
    refine ⟨w, c (w.vert ⟨0, by omega⟩) (w.vert ⟨1, by omega⟩), fun i => ?_⟩
    rcases i with ⟨idx, hidx⟩
    induction idx with
    | zero => rfl
    | succ m ih =>
      have hm : m + 1 < k := hidx
      have hprev := ih (by omega)
      have hstep := hadj m hm
      simpa [Fin.castSucc, Fin.succ] using hstep.symm.trans hprev

/-- Adjacent-arc characterization of monochromatic paths for `k ≥ 1`. -/
theorem hasMonoPath_iff_adj {n k : ℕ} {C : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c : Fin n → Fin n → C) :
    HasMonoPath T c k ↔
      ∃ p : DirPath T k, ∀ i : ℕ, (hi : i + 1 < k) →
        c (p.vert ⟨i, by omega⟩) (p.vert ⟨i + 1, by omega⟩) =
        c (p.vert ⟨i + 1, by omega⟩) (p.vert ⟨i + 2, by omega⟩) := by
  constructor
  · rintro ⟨p, col, hcol⟩
    refine ⟨p, fun i hi => ?_⟩
    have h1 := hcol ⟨i, by omega⟩
    have h2 := hcol ⟨i + 1, hi⟩
    simpa [Fin.castSucc, Fin.succ] using h1.trans h2.symm
  · rintro ⟨p, hadj⟩
    refine ⟨p, c (p.vert ⟨0, by omega⟩) (p.vert ⟨1, by omega⟩), fun i => ?_⟩
    rcases i with ⟨idx, hidx⟩
    induction idx with
    | zero => rfl
    | succ m ih =>
      have hm : m + 1 < k := hidx
      have hprev := ih (by omega)
      have hstep := hadj m hm
      simpa [Fin.castSucc, Fin.succ] using hstep.symm.trans hprev

/-- Avoidance for walks depends only on colour-equality between directed arcs of `T`. -/
theorem avoidsWalk_iff_of_eq_iff {n k l : ℕ} {C₁ C₂ : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c₁ : Fin n → Fin n → C₁) (c₂ : Fin n → Fin n → C₂)
    (heq : ∀ u₁ v₁ u₂ v₂, T.edge u₁ v₁ → T.edge u₂ v₂ →
      (c₁ u₁ v₁ = c₁ u₂ v₂ ↔ c₂ u₁ v₁ = c₂ u₂ v₂)) :
    AvoidsWalk k l T c₁ ↔ AvoidsWalk k l T c₂ := by
  have hm : HasMonoWalk T c₁ k ↔ HasMonoWalk T c₂ k := by
    rw [hasMonoWalk_iff_adj hk, hasMonoWalk_iff_adj hk]
    constructor <;> rintro ⟨w, h⟩ <;> refine ⟨w, fun i hi => ?_⟩
    · exact (heq _ _ _ _ (w.step ⟨i, by omega⟩) (w.step ⟨i + 1, hi⟩)).1 (h i hi)
    · exact (heq _ _ _ _ (w.step ⟨i, by omega⟩) (w.step ⟨i + 1, hi⟩)).2 (h i hi)
  have hr : HasRainbowWalk T c₁ l ↔ HasRainbowWalk T c₂ l := by
    constructor <;> rintro ⟨w, h⟩ <;> refine ⟨w, fun i j hij hcol => h i j hij ?_⟩
    · exact (heq _ _ _ _ (w.step i) (w.step j)).2 hcol
    · exact (heq _ _ _ _ (w.step i) (w.step j)).1 hcol
  exact and_congr (not_congr hm) (not_congr hr)

/-- Avoidance for paths depends only on colour-equality between directed arcs of `T`. -/
theorem avoidsPath_iff_of_eq_iff {n k l : ℕ} {C₁ C₂ : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c₁ : Fin n → Fin n → C₁) (c₂ : Fin n → Fin n → C₂)
    (heq : ∀ u₁ v₁ u₂ v₂, T.edge u₁ v₁ → T.edge u₂ v₂ →
      (c₁ u₁ v₁ = c₁ u₂ v₂ ↔ c₂ u₁ v₁ = c₂ u₂ v₂)) :
    AvoidsPath k l T c₁ ↔ AvoidsPath k l T c₂ := by
  have hm : HasMonoPath T c₁ k ↔ HasMonoPath T c₂ k := by
    rw [hasMonoPath_iff_adj hk, hasMonoPath_iff_adj hk]
    constructor <;> rintro ⟨p, h⟩ <;> refine ⟨p, fun i hi => ?_⟩
    · exact (heq _ _ _ _ (p.step ⟨i, by omega⟩) (p.step ⟨i + 1, hi⟩)).1 (h i hi)
    · exact (heq _ _ _ _ (p.step ⟨i, by omega⟩) (p.step ⟨i + 1, hi⟩)).2 (h i hi)
  have hr : HasRainbowPath T c₁ l ↔ HasRainbowPath T c₂ l := by
    constructor <;> rintro ⟨p, h⟩ <;> refine ⟨p, fun i j hij hcol => h i j hij ?_⟩
    · exact (heq _ _ _ _ (p.step i) (p.step j)).2 hcol
    · exact (heq _ _ _ _ (p.step i) (p.step j)).1 hcol
  exact and_congr (not_congr hm) (not_congr hr)

end TournamentDefs

section PullbackAndIso

/-- Induced subtournament pulled back along an injective map `f : Fin m → Fin n`. -/
def Tournament.pullback {m n : ℕ} (T : Tournament n) (f : Fin m → Fin n)
    (hf : Function.Injective f) : Tournament m where
  edge u v := T.edge (f u) (f v)
  irrefl u := T.irrefl (f u)
  asym u v := T.asym (f u) (f v)
  complete u v huv := T.complete (f u) (f v) (fun h => huv (hf h))

/-- Push a directed walk along an injective pullback. -/
def DirWalk.mapPullback {m n r : ℕ} {T : Tournament n} {f : Fin m → Fin n}
    {hf : Function.Injective f} (w : DirWalk (T.pullback f hf) r) : DirWalk T r where
  vert i := f (w.vert i)
  step i := w.step i

/-- Push a directed path along an injective pullback. -/
def DirPath.mapPullback {m n r : ℕ} {T : Tournament n} {f : Fin m → Fin n}
    {hf : Function.Injective f} (p : DirPath (T.pullback f hf) r) : DirPath T r where
  vert i := f (p.vert i)
  step i := p.step i
  inj := hf.comp p.inj

/-- Walk avoidance passes to every induced subtournament. -/
theorem avoidsWalk_pullback {m n k l : ℕ} {C : Type*}
    (T : Tournament n) (c : Fin n → Fin n → C)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (h : AvoidsWalk k l T c) :
    AvoidsWalk k l (T.pullback f hf) (fun u v => c (f u) (f v)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, col, hcol⟩
    exact h.1 ⟨w.mapPullback, col, hcol⟩
  · rintro ⟨w, hrb⟩
    exact h.2 ⟨w.mapPullback, hrb⟩

/-- Path avoidance passes to every induced subtournament. -/
theorem avoidsPath_pullback {m n k l : ℕ} {C : Type*}
    (T : Tournament n) (c : Fin n → Fin n → C)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (h : AvoidsPath k l T c) :
    AvoidsPath k l (T.pullback f hf) (fun u v => c (f u) (f v)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, col, hcol⟩
    exact h.1 ⟨p.mapPullback, col, hcol⟩
  · rintro ⟨p, hrb⟩
    exact h.2 ⟨p.mapPullback, hrb⟩

/-- Downward closure of walk avoidance to an `m`-vertex prefix subtournament (`m ≤ n`). -/
theorem avoidsWalk_subtournament {m n k l : ℕ} {C : Type*} (hmn : m ≤ n)
    (T : Tournament n) (c : Fin n → Fin n → C) (h : AvoidsWalk k l T c) :
    AvoidsWalk k l (T.pullback (Fin.castLE hmn) (Fin.castLE_injective hmn))
      (fun u v => c (Fin.castLE hmn u) (Fin.castLE hmn v)) :=
  avoidsWalk_pullback T c (Fin.castLE hmn) (Fin.castLE_injective hmn) h

/-- Downward closure of path avoidance to an `m`-vertex prefix subtournament (`m ≤ n`). -/
theorem avoidsPath_subtournament {m n k l : ℕ} {C : Type*} (hmn : m ≤ n)
    (T : Tournament n) (c : Fin n → Fin n → C) (h : AvoidsPath k l T c) :
    AvoidsPath k l (T.pullback (Fin.castLE hmn) (Fin.castLE_injective hmn))
      (fun u v => c (Fin.castLE hmn u) (Fin.castLE hmn v)) :=
  avoidsPath_pullback T c (Fin.castLE hmn) (Fin.castLE_injective hmn) h

/-- Walk avoidance is invariant under tournament relabelling `e : Fin n ≃ Fin n`. -/
theorem avoidsWalk_iso {n k l : ℕ} {C : Type*}
    (T : Tournament n) (c : Fin n → Fin n → C) (e : Fin n ≃ Fin n) :
    AvoidsWalk k l (T.pullback e e.injective) (fun u v => c (e u) (e v)) ↔ AvoidsWalk k l T c := by
  constructor
  · intro h
    have hback := avoidsWalk_pullback (T.pullback e e.injective) (fun u v => c (e u) (e v))
      e.symm e.symm.injective h
    have hT : (T.pullback e e.injective).pullback e.symm e.symm.injective = T := by
      cases T
      simp [Tournament.pullback]
    have hc : (fun u v => c (e (e.symm u)) (e (e.symm v))) = c := by
      funext u v; simp
    rwa [hT, hc] at hback
  · exact avoidsWalk_pullback T c e e.injective

/-- Path avoidance is invariant under tournament relabelling `e : Fin n ≃ Fin n`. -/
theorem avoidsPath_iso {n k l : ℕ} {C : Type*}
    (T : Tournament n) (c : Fin n → Fin n → C) (e : Fin n ≃ Fin n) :
    AvoidsPath k l (T.pullback e e.injective) (fun u v => c (e u) (e v)) ↔ AvoidsPath k l T c := by
  constructor
  · intro h
    have hback := avoidsPath_pullback (T.pullback e e.injective) (fun u v => c (e u) (e v))
      e.symm e.symm.injective h
    have hT : (T.pullback e e.injective).pullback e.symm e.symm.injective = T := by
      cases T
      simp [Tournament.pullback]
    have hc : (fun u v => c (e (e.symm u)) (e (e.symm v))) = c := by
      funext u v; simp
    rwa [hT, hc] at hback
  · exact avoidsPath_pullback T c e e.injective

end PullbackAndIso

section ExistenceAndFiniteColorReduction

/-- There exists an `n`-vertex tournament and an edge colouring (with arbitrary colour set)
avoiding monochromatic directed walks of length `k` and rainbow directed walks of length `l`. -/
def ExistsAvoidingWalk (n k l : ℕ) : Prop :=
  ∃ (T : Tournament n) (C : Type) (c : Fin n → Fin n → C), AvoidsWalk k l T c

/-- There exists an `n`-vertex tournament and an edge colouring avoiding monochromatic directed
paths of length `k` and rainbow directed paths of length `l`. -/
def ExistsAvoidingPath (n k l : ℕ) : Prop :=
  ∃ (T : Tournament n) (C : Type) (c : Fin n → Fin n → C), AvoidsPath k l T c

/-- Existence of a walk-avoiding `n`-vertex tournament coloured with `Fin q`. -/
def ExistsAvoidingWalkFin (n q k l : ℕ) : Prop :=
  ∃ (T : Tournament n) (c : Fin n → Fin n → Fin q), AvoidsWalk k l T c

/-- Existence of a path-avoiding `n`-vertex tournament coloured with `Fin q`. -/
def ExistsAvoidingPathFin (n q k l : ℕ) : Prop :=
  ∃ (T : Tournament n) (c : Fin n → Fin n → Fin q), AvoidsPath k l T c

theorem existsAvoidingWalk_implies_existsAvoidingPath {n k l : ℕ}
    (h : ExistsAvoidingWalk n k l) : ExistsAvoidingPath n k l := by
  rcases h with ⟨T, C, c, hc⟩
  exact ⟨T, C, c, avoidsWalk_implies_avoidsPath hc⟩

theorem existsAvoidingWalk_of_le {m n k l : ℕ} (hmn : m ≤ n)
    (h : ExistsAvoidingWalk n k l) : ExistsAvoidingWalk m k l := by
  rcases h with ⟨T, C, c, hc⟩
  exact ⟨T.pullback (Fin.castLE hmn) (Fin.castLE_injective hmn), C,
    fun u v => c (Fin.castLE hmn u) (Fin.castLE hmn v),
    avoidsWalk_subtournament hmn T c hc⟩

theorem existsAvoidingPath_of_le {m n k l : ℕ} (hmn : m ≤ n)
    (h : ExistsAvoidingPath n k l) : ExistsAvoidingPath m k l := by
  rcases h with ⟨T, C, c, hc⟩
  exact ⟨T.pullback (Fin.castLE hmn) (Fin.castLE_injective hmn), C,
    fun u v => c (Fin.castLE hmn u) (Fin.castLE hmn v),
    avoidsPath_subtournament hmn T c hc⟩

/-- Triangular edge index `b * (b - 1) / 2 + a` for an ordered pair `a < b < n`. -/
def triIdx (a b : ℕ) : ℕ :=
  b * (b - 1) / 2 + a

theorem triIdx_lt {a b n : ℕ} (hab : a < b) (hbn : b < n) :
    triIdx a b < n * (n - 1) / 2 := by
  unfold triIdx
  have hstep : b * (b - 1) / 2 + b = (b + 1) * b / 2 := by
    have hmul : b * (b - 1) + 2 * b = (b + 1) * b := by
      cases b with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add]; ring
    omega
  have hmono : (b + 1) * b / 2 ≤ n * (n - 1) / 2 := by
    apply Nat.div_le_div_right
    have h1 : b + 1 ≤ n := hbn
    have h2 : b ≤ n - 1 := by omega
    exact Nat.mul_le_mul h1 h2
  omega

theorem triIdx_inj {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (heq : triIdx a₁ b₁ = triIdx a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have := triIdx_lt h1 hlt
    unfold triIdx at heq this
    omega
  · unfold triIdx at heq
    exact ⟨by omega, rfl⟩
  · have := triIdx_lt h2 hgt
    unfold triIdx at heq this
    omega

/-- Any edge colouring `c : Fin n → Fin n → C` (over ANY universe `C : Type*`) of a tournament
on `n ≥ 2` vertices can be compressed into `Fin (n * (n - 1) / 2)` while preserving colour
equality on every pair of directed arcs. -/
theorem exists_fin_edges_recoloring {n : ℕ} {C : Type*} (hn : 2 ≤ n)
    (T : Tournament n) (c : Fin n → Fin n → C) :
    ∃ c' : Fin n → Fin n → Fin (n * (n - 1) / 2),
      ∀ u₁ v₁ u₂ v₂, T.edge u₁ v₁ → T.edge u₂ v₂ →
        (c u₁ v₁ = c u₂ v₂ ↔ c' u₁ v₁ = c' u₂ v₂) := by
  classical
  let M := n * (n - 1) / 2
  have hM : 0 < M := by
    have : 2 ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      have := Nat.mul_le_mul hn h1
      omega
    omega
  -- Canonical undirected edge index in `Fin M` for distinct vertices `u ≠ v`.
  let eIdx (u v : Fin n) : Fin M :=
    if hlt : u.val < v.val then ⟨triIdx u.val v.val, triIdx_lt hlt v.isLt⟩
    else if hgt : v.val < u.val then ⟨triIdx v.val u.val, triIdx_lt hgt u.isLt⟩
    else ⟨0, hM⟩
  -- For any colour `x : C`, collect all indices `eIdx u v` of arcs coloured `x`.
  let arcSet (x : C) : Finset (Fin M) :=
    (Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => T.edge p.1 p.2 ∧ c p.1 p.2 = x)
      |>.image (fun p => eIdx p.1 p.2)
  let compress (x : C) : Fin M :=
    if hne : (arcSet x).Nonempty then (arcSet x).min' hne else ⟨0, hM⟩
  have hmem_self : ∀ u v : Fin n, T.edge u v → eIdx u v ∈ arcSet (c u v) := by
    intro u v huv
    rw [Finset.mem_image]
    exact ⟨(u, v), by simp [huv], rfl⟩
  have heIdx_mem_eq : ∀ {x : C} {i : Fin M}, i ∈ arcSet x →
      ∃ u v : Fin n, T.edge u v ∧ c u v = x ∧ eIdx u v = i := by
    intro x i hi
    rw [Finset.mem_image] at hi
    rcases hi with ⟨⟨u, v⟩, hp, hidx⟩
    rw [Finset.mem_filter] at hp
    exact ⟨u, v, hp.2.1, hp.2.2, hidx⟩
  have heIdx_arc_inj : ∀ {u₁ v₁ u₂ v₂ : Fin n}, T.edge u₁ v₁ → T.edge u₂ v₂ →
      eIdx u₁ v₁ = eIdx u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2 heq
    have hne1 : u₁.val ≠ v₁.val := Fin.val_ne_of_ne (T.ne_of_edge h1)
    have hne2 : u₂.val ≠ v₂.val := Fin.val_ne_of_ne (T.ne_of_edge h2)
    have hval := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · simp only [eIdx, hlt1, hlt2, ↓reduceDIte] at hval
      rcases triIdx_inj hlt1 hlt2 hval with ⟨hu, hv⟩
      exact ⟨Fin.ext hu, Fin.ext hv⟩
    · simp only [eIdx, hlt1, show ¬ u₂.val < v₂.val by omega, hgt2, ↓reduceDIte] at hval
      rcases triIdx_inj hlt1 hgt2 hval with ⟨hu, hv⟩
      have hu' : u₁ = v₂ := Fin.ext hu
      have hv' : v₁ = u₂ := Fin.ext hv
      subst hu'; subst hv'
      exact absurd h2 (T.asym _ _ h1)
    · simp only [eIdx, show ¬ u₁.val < v₁.val by omega, hgt1, hlt2, ↓reduceDIte] at hval
      rcases triIdx_inj hgt1 hlt2 hval with ⟨hu, hv⟩
      have hu' : v₁ = u₂ := Fin.ext hu
      have hv' : u₁ = v₂ := Fin.ext hv
      subst hu'; subst hv'
      exact absurd h2 (T.asym _ _ h1)
    · simp only [eIdx, show ¬ u₁.val < v₁.val by omega, hgt1,
        show ¬ u₂.val < v₂.val by omega, hgt2, ↓reduceDIte] at hval
      rcases triIdx_inj hgt1 hgt2 hval with ⟨hv, hu⟩
      exact ⟨Fin.ext hu, Fin.ext hv⟩
  refine ⟨fun u v => compress (c u v), fun u₁ v₁ u₂ v₂ h1 h2 => ?_⟩
  constructor
  · intro h; dsimp only; rw [h]
  · intro hcomp
    have hne1 : (arcSet (c u₁ v₁)).Nonempty := ⟨eIdx u₁ v₁, hmem_self u₁ v₁ h1⟩
    have hne2 : (arcSet (c u₂ v₂)).Nonempty := ⟨eIdx u₂ v₂, hmem_self u₂ v₂ h2⟩
    have hmin1_mem : (arcSet (c u₁ v₁)).min' hne1 ∈ arcSet (c u₁ v₁) := Finset.min'_mem _ hne1
    have hmin2_mem : (arcSet (c u₂ v₂)).min' hne2 ∈ arcSet (c u₂ v₂) := Finset.min'_mem _ hne2
    simp only [compress, hne1, hne2, ↓reduceDIte] at hcomp
    rw [hcomp] at hmin1_mem
    rcases heIdx_mem_eq hmin1_mem with ⟨a₁, b₁, hab1, hc1, hi1⟩
    rcases heIdx_mem_eq hmin2_mem with ⟨a₂, b₂, hab2, hc2, hi2⟩
    rcases heIdx_arc_inj hab1 hab2 (hi1.trans hi2.symm) with ⟨rfl, rfl⟩
    exact hc1.symm.trans hc2

/-- Universe-polymorphic compression: avoiding `(k, l)` for walks over ANY colour type `C : Type*`
implies `ExistsAvoidingWalk n k l`. -/
theorem avoidsWalk_implies_existsAvoidingWalk {n k l : ℕ} {C : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c : Fin n → Fin n → C) (h : AvoidsWalk k l T c) :
    ExistsAvoidingWalk n k l := by
  by_cases hn : 2 ≤ n
  · rcases exists_fin_edges_recoloring hn T c with ⟨c', hcc'⟩
    exact ⟨T, Fin (n * (n - 1) / 2), c', (avoidsWalk_iff_of_eq_iff hk T c c' hcc').1 h⟩
  · -- For `n ≤ 1`, `T` has no edges, so any colouring over `PUnit` has identical behaviour.
    have hnoedge : ∀ u v : Fin n, ¬ T.edge u v := fun u v huv =>
      T.ne_of_edge huv (Fin.ext (by omega))
    refine ⟨T, PUnit, fun _ _ => PUnit.unit, ?_⟩
    exact (avoidsWalk_iff_of_eq_iff hk T c (fun _ _ => PUnit.unit)
      (fun u₁ v₁ _ _ h1 _ => absurd h1 (hnoedge u₁ v₁))).1 h

/-- Universe-polymorphic compression: avoiding `(k, l)` for paths over ANY colour type `C : Type*`
implies `ExistsAvoidingPath n k l`. -/
theorem avoidsPath_implies_existsAvoidingPath {n k l : ℕ} {C : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c : Fin n → Fin n → C) (h : AvoidsPath k l T c) :
    ExistsAvoidingPath n k l := by
  by_cases hn : 2 ≤ n
  · rcases exists_fin_edges_recoloring hn T c with ⟨c', hcc'⟩
    exact ⟨T, Fin (n * (n - 1) / 2), c', (avoidsPath_iff_of_eq_iff hk T c c' hcc').1 h⟩
  · have hnoedge : ∀ u v : Fin n, ¬ T.edge u v := fun u v huv =>
      T.ne_of_edge huv (Fin.ext (by omega))
    refine ⟨T, PUnit, fun _ _ => PUnit.unit, ?_⟩
    exact (avoidsPath_iff_of_eq_iff hk T c (fun _ _ => PUnit.unit)
      (fun u₁ v₁ _ _ h1 _ => absurd h1 (hnoedge u₁ v₁))).1 h

/-- **Finite-Colour Reduction (Walks, exact edge count):** for `n ≥ 2` and `k ≥ 1`, avoiding
`(k, l)` over an arbitrary colour type is equivalent to avoiding `(k, l)` over
`Fin (n * (n - 1) / 2)`. -/
theorem existsAvoidingWalk_iff_fin_edges {n k l : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ExistsAvoidingWalk n k l ↔ ExistsAvoidingWalkFin n (n * (n - 1) / 2) k l := by
  constructor
  · rintro ⟨T, C, c, hc⟩
    rcases exists_fin_edges_recoloring hn T c with ⟨c', hcc'⟩
    exact ⟨T, c', (avoidsWalk_iff_of_eq_iff hk T c c' hcc').1 hc⟩
  · rintro ⟨T, c, hc⟩
    exact ⟨T, Fin (n * (n - 1) / 2), c, hc⟩

/-- **Finite-Colour Reduction (Paths, exact edge count):** for `n ≥ 2` and `k ≥ 1`, avoiding
`(k, l)` over an arbitrary colour type is equivalent to avoiding `(k, l)` over
`Fin (n * (n - 1) / 2)`. -/
theorem existsAvoidingPath_iff_fin_edges {n k l : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ExistsAvoidingPath n k l ↔ ExistsAvoidingPathFin n (n * (n - 1) / 2) k l := by
  constructor
  · rintro ⟨T, C, c, hc⟩
    rcases exists_fin_edges_recoloring hn T c with ⟨c', hcc'⟩
    exact ⟨T, c', (avoidsPath_iff_of_eq_iff hk T c c' hcc').1 hc⟩
  · rintro ⟨T, c, hc⟩
    exact ⟨T, Fin (n * (n - 1) / 2), c, hc⟩

/-- **Finite-Colour Reduction (Walks, `n^2` bound):** valid for all `n ≥ 1, k ≥ 1`. -/
theorem existsAvoidingWalk_iff_fin_sq {n k l : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ExistsAvoidingWalk n k l ↔ ExistsAvoidingWalkFin n (n * n) k l := by
  constructor
  · rintro ⟨T, C, c, hc⟩
    by_cases hn2 : 2 ≤ n
    · rcases exists_fin_edges_recoloring hn2 T c with ⟨c', hcc'⟩
      have hle : n * (n - 1) / 2 ≤ n * n := by
        have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        exact le_trans (Nat.div_le_self _ 2) h1
      let c'' : Fin n → Fin n → Fin (n * n) := fun u v => Fin.castLE hle (c' u v)
      have hcc'' : ∀ u₁ v₁ u₂ v₂, T.edge u₁ v₁ → T.edge u₂ v₂ →
          (c u₁ v₁ = c u₂ v₂ ↔ c'' u₁ v₁ = c'' u₂ v₂) := fun u₁ v₁ u₂ v₂ h1 h2 => by
        rw [hcc' u₁ v₁ u₂ v₂ h1 h2]
        exact (Fin.castLE_injective hle).eq_iff.symm
      exact ⟨T, c'', (avoidsWalk_iff_of_eq_iff hk T c c'' hcc'').1 hc⟩
    · have hnoedge : ∀ u v : Fin n, ¬ T.edge u v := fun u v huv =>
        T.ne_of_edge huv (Fin.ext (by omega))
      have hsq : 0 < n * n := Nat.mul_pos hn hn
      let c'' : Fin n → Fin n → Fin (n * n) := fun _ _ => ⟨0, hsq⟩
      exact ⟨T, c'', (avoidsWalk_iff_of_eq_iff hk T c c''
        (fun u₁ v₁ _ _ h1 _ => absurd h1 (hnoedge u₁ v₁))).1 hc⟩
  · rintro ⟨T, c, hc⟩
    exact ⟨T, Fin (n * n), c, hc⟩

/-- **Finite-Colour Reduction (Paths, `n^2` bound):** valid for all `n ≥ 1, k ≥ 1`. -/
theorem existsAvoidingPath_iff_fin_sq {n k l : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ExistsAvoidingPath n k l ↔ ExistsAvoidingPathFin n (n * n) k l := by
  constructor
  · rintro ⟨T, C, c, hc⟩
    by_cases hn2 : 2 ≤ n
    · rcases exists_fin_edges_recoloring hn2 T c with ⟨c', hcc'⟩
      have hle : n * (n - 1) / 2 ≤ n * n := by
        have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        exact le_trans (Nat.div_le_self _ 2) h1
      let c'' : Fin n → Fin n → Fin (n * n) := fun u v => Fin.castLE hle (c' u v)
      have hcc'' : ∀ u₁ v₁ u₂ v₂, T.edge u₁ v₁ → T.edge u₂ v₂ →
          (c u₁ v₁ = c u₂ v₂ ↔ c'' u₁ v₁ = c'' u₂ v₂) := fun u₁ v₁ u₂ v₂ h1 h2 => by
        rw [hcc' u₁ v₁ u₂ v₂ h1 h2]
        exact (Fin.castLE_injective hle).eq_iff.symm
      exact ⟨T, c'', (avoidsPath_iff_of_eq_iff hk T c c'' hcc'').1 hc⟩
    · have hnoedge : ∀ u v : Fin n, ¬ T.edge u v := fun u v huv =>
        T.ne_of_edge huv (Fin.ext (by omega))
      have hsq : 0 < n * n := Nat.mul_pos hn hn
      let c'' : Fin n → Fin n → Fin (n * n) := fun _ _ => ⟨0, hsq⟩
      exact ⟨T, c'', (avoidsPath_iff_of_eq_iff hk T c c''
        (fun u₁ v₁ _ _ h1 _ => absurd h1 (hnoedge u₁ v₁))).1 hc⟩
  · rintro ⟨T, c, hc⟩
    exact ⟨T, Fin (n * n), c, hc⟩

end ExistenceAndFiniteColorReduction

section Thresholds

/-- `M` is the exact walk threshold `t_walk(k, l)`: there exists a `(k, l)`-walk-avoiding
tournament on `M` vertices, and none on `M + 1` vertices. -/
def IsExactWalkThreshold (k l M : ℕ) : Prop :=
  ExistsAvoidingWalk M k l ∧ ¬ ExistsAvoidingWalk (M + 1) k l

/-- `M` is the exact path threshold `t_path(k, l)`: there exists a `(k, l)`-path-avoiding
tournament on `M` vertices, and none on `M + 1` vertices. -/
def IsExactPathThreshold (k l M : ℕ) : Prop :=
  ExistsAvoidingPath M k l ∧ ¬ ExistsAvoidingPath (M + 1) k l

/-- The exact walk threshold function `t_walk(k, l)` (supremum of orders of avoiding tournaments). -/
noncomputable def t_walk (k l : ℕ) : ℕ :=
  sSup { n : ℕ | ExistsAvoidingWalk n k l }

/-- The exact path threshold function `t_path(k, l)` (supremum of orders of avoiding tournaments). -/
noncomputable def t_path (k l : ℕ) : ℕ :=
  sSup { n : ℕ | ExistsAvoidingPath n k l }

theorem isExactWalkThreshold_iff_forall {k l M : ℕ} :
    IsExactWalkThreshold k l M ↔
      (∀ n ≤ M, ExistsAvoidingWalk n k l) ∧ (∀ n > M, ¬ ExistsAvoidingWalk n k l) := by
  constructor
  · rintro ⟨hM, hno⟩
    refine ⟨fun n hn => existsAvoidingWalk_of_le hn hM, fun n hn hex => ?_⟩
    exact hno (existsAvoidingWalk_of_le (Nat.succ_le_of_lt hn) hex)
  · rintro ⟨h1, h2⟩
    exact ⟨h1 M le_rfl, h2 (M + 1) (Nat.lt_succ_self M)⟩

theorem isExactPathThreshold_iff_forall {k l M : ℕ} :
    IsExactPathThreshold k l M ↔
      (∀ n ≤ M, ExistsAvoidingPath n k l) ∧ (∀ n > M, ¬ ExistsAvoidingPath n k l) := by
  constructor
  · rintro ⟨hM, hno⟩
    refine ⟨fun n hn => existsAvoidingPath_of_le hn hM, fun n hn hex => ?_⟩
    exact hno (existsAvoidingPath_of_le (Nat.succ_le_of_lt hn) hex)
  · rintro ⟨h1, h2⟩
    exact ⟨h1 M le_rfl, h2 (M + 1) (Nat.lt_succ_self M)⟩

theorem t_walk_eq_of_isExact {k l M : ℕ} (h : IsExactWalkThreshold k l M) :
    t_walk k l = M := by
  unfold t_walk
  have hall := isExactWalkThreshold_iff_forall.1 h
  apply le_antisymm
  · apply csSup_le ⟨M, h.1⟩
    intro n hn
    by_contra hgt
    exact hall.2 n (by omega) hn
  · have hbdd : BddAbove { n : ℕ | ExistsAvoidingWalk n k l } :=
      ⟨M, fun n hn => by by_contra hgt; exact hall.2 n (by omega) hn⟩
    exact le_csSup hbdd h.1

theorem t_path_eq_of_isExact {k l M : ℕ} (h : IsExactPathThreshold k l M) :
    t_path k l = M := by
  unfold t_path
  have hall := isExactPathThreshold_iff_forall.1 h
  apply le_antisymm
  · apply csSup_le ⟨M, h.1⟩
    intro n hn
    by_contra hgt
    exact hall.2 n (by omega) hn
  · have hbdd : BddAbove { n : ℕ | ExistsAvoidingPath n k l } :=
      ⟨M, fun n hn => by by_contra hgt; exact hall.2 n (by omega) hn⟩
    exact le_csSup hbdd h.1

theorem le_t_walk_of_existsAvoidingWalk {n k l M : ℕ}
    (hex : ExistsAvoidingWalk n k l) (hbd : ¬ ExistsAvoidingWalk (M + 1) k l) :
    n ≤ t_walk k l := by
  unfold t_walk
  have hbdd : BddAbove { n : ℕ | ExistsAvoidingWalk n k l } :=
    ⟨M, fun m hm => by by_contra hgt; exact hbd (existsAvoidingWalk_of_le (by omega) hm)⟩
  exact le_csSup hbdd hex

theorem t_walk_le_t_path {k l M : ℕ}
    (hne : ∃ n, ExistsAvoidingWalk n k l) (hbd : ¬ ExistsAvoidingPath (M + 1) k l) :
    t_walk k l ≤ t_path k l := by
  unfold t_walk t_path
  apply csSup_le_csSup _ hne (fun n hn => existsAvoidingWalk_implies_existsAvoidingPath hn)
  refine ⟨M, fun m hm => ?_⟩
  by_contra hgt
  exact hbd (existsAvoidingPath_of_le (by omega) hm)

/-- **Master Walk+Path Sandwich:** a walk-avoiding construction on `M` vertices combined with
a path-avoiding impossibility on `M + 1` vertices simultaneously settles BOTH Conjecture 1.7
(`t_walk k l = M`) AND Conjecture 5.3 (`t_path k l = M`). -/
theorem exact_both_of_walk_lower_path_upper {k l M : ℕ}
    (hlow : ExistsAvoidingWalk M k l) (hup : ¬ ExistsAvoidingPath (M + 1) k l) :
    IsExactWalkThreshold k l M ∧ IsExactPathThreshold k l M ∧
      t_walk k l = M ∧ t_path k l = M := by
  have hwalk : IsExactWalkThreshold k l M :=
    ⟨hlow, fun h => hup (existsAvoidingWalk_implies_existsAvoidingPath h)⟩
  have hpath : IsExactPathThreshold k l M :=
    ⟨existsAvoidingWalk_implies_existsAvoidingPath hlow, hup⟩
  exact ⟨hwalk, hpath, t_walk_eq_of_isExact hwalk, t_path_eq_of_isExact hpath⟩

end Thresholds

section RedeiAndTransitive

/-- **Rédei's Theorem (1934):** every tournament on `n ≥ 1` vertices contains a directed
Hamiltonian path (a `DirPath` of length `n - 1`). -/
theorem exists_hamiltonian_path :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (T : Tournament n), Nonempty (DirPath T (n - 1)) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ T
    cases m with
    | zero =>
      refine ⟨⟨⟨fun _ => ⟨0, by omega⟩, fun i => Fin.elim0 i⟩, ?_⟩⟩
      intro a b _
      exact Fin.ext (by omega)
    | succ r =>
      -- Pull back `T` to the first `r + 1` vertices via `Fin.castSucc`.
      let T' : Tournament (r + 1) := T.pullback Fin.castSucc (Fin.castSucc_injective (r + 1))
      rcases ih (Nat.succ_pos r) T' with ⟨p⟩
      let x : Fin (r + 2) := Fin.last (r + 1)
      let v : Fin (r + 1) → Fin (r + 2) := fun i => Fin.castSucc (p.vert i)
      have hv_ne_x : ∀ i : Fin (r + 1), v i ≠ x := fun i => Fin.castSucc_ne_last (p.vert i)
      have hv_inj : Function.Injective v :=
        (Fin.castSucc_injective (r + 1)).comp p.inj
      have hv_step : ∀ i : Fin r, T.edge (v i.castSucc) (v i.succ) := fun i => p.step i
      classical
      by_cases hhead : T.edge x (v 0)
      · -- Insert `x` at the beginning of the path.
        let w : Fin (r + 2) → Fin (r + 2) := fun i =>
          if h0 : i.val = 0 then x else v ⟨i.val - 1, by omega⟩
        refine ⟨⟨⟨w, ?_⟩, ?_⟩⟩
        · intro i
          by_cases h0 : i.val = 0
          · have h1 : i.castSucc.val = 0 := h0
            have h2 : i.succ.val ≠ 0 := by simp [Fin.succ]
            simp only [w, h1, h2, ↓reduceDIte]
            have h0' : (⟨i.succ.val - 1, by omega⟩ : Fin (r + 1)) = 0 := by
              ext; simp [Fin.succ, h0]
            rw [h0']
            exact hhead
          · have h1 : i.castSucc.val ≠ 0 := h0
            have h2 : i.succ.val ≠ 0 := by simp [Fin.succ]
            simp only [w, h1, h2, ↓reduceDIte]
            have hidx := hv_step ⟨i.val - 1, by omega⟩
            have heq1 : (⟨i.val - 1, by omega⟩ : Fin r).castSucc = ⟨i.castSucc.val - 1, by omega⟩ := by
              ext; simp [Fin.castSucc]
            have heq2 : (⟨i.val - 1, by omega⟩ : Fin r).succ = ⟨i.succ.val - 1, by omega⟩ := by
              ext; simp [Fin.succ]; omega
            rwa [heq1, heq2] at hidx
        · intro a b hab
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
          · exact Fin.ext (ha.trans hb.symm)
          · simp only [w, ha, hb, ↓reduceDIte] at hab
            exact absurd hab.symm (hv_ne_x _)
          · simp only [w, ha, hb, ↓reduceDIte] at hab
            exact absurd hab (hv_ne_x _)
          · simp only [w, ha, hb, ↓reduceDIte] at hab
            have hval := congrArg Fin.val (hv_inj hab)
            dsimp only at hval
            exact Fin.ext (by omega)
      · -- Since `¬ x → v 0`, we have `v 0 → x`.
        have h0x : T.edge (v 0) x := (T.not_edge_iff_edge_symm (hv_ne_x 0).symm).1 hhead
        by_cases hall : ∀ i : Fin (r + 1), T.edge (v i) x
        · -- Insert `x` at the end of the path.
          let w : Fin (r + 2) → Fin (r + 2) := fun i =>
            if hlt : i.val < r + 1 then v ⟨i.val, hlt⟩ else x
          refine ⟨⟨⟨w, ?_⟩, ?_⟩⟩
          · intro i
            by_cases hlt : i.val < r
            · have h1 : i.castSucc.val < r + 1 := by simp [Fin.castSucc]; omega
              have h2 : i.succ.val < r + 1 := by simp [Fin.succ]; omega
              simp only [w, h1, h2, ↓reduceDIte]
              exact hv_step ⟨i.val, hlt⟩
            · have h1 : i.castSucc.val < r + 1 := by simp [Fin.castSucc]; omega
              have h2 : ¬ i.succ.val < r + 1 := by simp [Fin.succ]; omega
              simp only [w, h1, h2, ↓reduceDIte]
              exact hall ⟨i.castSucc.val, h1⟩
          · intro a b hab
            by_cases ha : a.val < r + 1 <;> by_cases hb : b.val < r + 1
            · simp only [w, ha, hb, ↓reduceDIte] at hab
              have hval := congrArg Fin.val (hv_inj hab)
              dsimp only at hval
              exact Fin.ext hval
            · simp only [w, ha, hb, ↓reduceDIte] at hab
              exact absurd hab (hv_ne_x _)
            · simp only [w, ha, hb, ↓reduceDIte] at hab
              exact absurd hab.symm (hv_ne_x _)
            · exact Fin.ext (by omega)
        · -- Find the smallest `j` with `¬ T.edge (v j) x` (so `j > 0`, `v (j-1) → x → v j`).
          push Not at hall
          let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun i => ¬ T.edge (v i) x)
          have hSne : S.Nonempty := by
            rcases hall with ⟨i₀, hi₀⟩
            exact ⟨i₀, by simp [S, hi₀]⟩
          let j : Fin (r + 1) := S.min' hSne
          have hj_not : ¬ T.edge (v j) x := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
          have hxj : T.edge x (v j) := (T.not_edge_iff_edge_symm (hv_ne_x j)).1 hj_not
          have hj_pos : 0 < j.val := by
            by_contra h0
            have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
            rw [hj0] at hj_not
            exact hj_not h0x
          have hprev_x : T.edge (v ⟨j.val - 1, by omega⟩) x := by
            by_contra hnot
            have hmem : (⟨j.val - 1, by omega⟩ : Fin (r + 1)) ∈ S := by simp [S, hnot]
            have hle := Finset.min'_le S _ hmem
            have : j.val ≤ j.val - 1 := hle
            omega
          -- Insert `x` at position `j.val` between `v (j - 1)` and `v j`.
          let w : Fin (r + 2) → Fin (r + 2) := fun i =>
            if hlt : i.val < j.val then v ⟨i.val, by omega⟩
            else if heq : i.val = j.val then x
            else v ⟨i.val - 1, by omega⟩
          refine ⟨⟨⟨w, ?_⟩, ?_⟩⟩
          · intro i
            rcases lt_trichotomy i.val (j.val - 1) with hlt | heq | hgt
            · have h1 : i.castSucc.val < j.val := by simp [Fin.castSucc]; omega
              have h2 : i.succ.val < j.val := by simp [Fin.succ]; omega
              simp only [w, h1, h2, ↓reduceDIte]
              exact hv_step ⟨i.val, by omega⟩
            · have h1 : i.castSucc.val < j.val := by simp [Fin.castSucc]; omega
              have h2e : i.succ.val = j.val := by simp [Fin.succ]; omega
              simp only [w, h1, h2e, lt_irrefl, ↓reduceDIte]
              have hidx : (⟨i.castSucc.val, by omega⟩ : Fin (r + 1)) = ⟨j.val - 1, by omega⟩ := by
                ext; simp [Fin.castSucc]; omega
              rw [hidx]
              exact hprev_x
            · by_cases hij : i.val = j.val
              · have h1e : i.castSucc.val = j.val := by simp [Fin.castSucc]; omega
                have h2n : ¬ i.succ.val < j.val := by simp [Fin.succ]; omega
                have h2e : i.succ.val ≠ j.val := by simp [Fin.succ]; omega
                simp only [w, h1e, lt_irrefl, h2n, h2e, ↓reduceDIte]
                have hidx : (⟨i.succ.val - 1, by omega⟩ : Fin (r + 1)) = j := by
                  ext; simp [Fin.succ]; omega
                rw [hidx]
                exact hxj
              · have h1n : ¬ i.castSucc.val < j.val := by simp [Fin.castSucc]; omega
                have h1e : i.castSucc.val ≠ j.val := by simp [Fin.castSucc]; omega
                have h2n : ¬ i.succ.val < j.val := by simp [Fin.succ]; omega
                have h2e : i.succ.val ≠ j.val := by simp [Fin.succ]; omega
                simp only [w, h1n, h1e, h2n, h2e, ↓reduceDIte]
                have hstep := hv_step ⟨i.val - 1, by omega⟩
                have heq1 : (⟨i.val - 1, by omega⟩ : Fin r).castSucc =
                    ⟨i.castSucc.val - 1, by omega⟩ := by ext; simp [Fin.castSucc]
                have heq2 : (⟨i.val - 1, by omega⟩ : Fin r).succ =
                    ⟨i.succ.val - 1, by omega⟩ := by ext; simp [Fin.succ]; omega
                rwa [heq1, heq2] at hstep
          · intro a b hab
            by_cases ha1 : a.val < j.val <;> by_cases hb1 : b.val < j.val
            · simp only [w, ha1, hb1, ↓reduceDIte] at hab
              have hval := congrArg Fin.val (hv_inj hab)
              dsimp only at hval
              exact Fin.ext hval
            · by_cases hb2 : b.val = j.val
              · simp only [w, ha1, hb2, lt_irrefl, ↓reduceDIte] at hab
                exact absurd hab (hv_ne_x _)
              · simp only [w, ha1, hb1, hb2, ↓reduceDIte] at hab
                have hval := congrArg Fin.val (hv_inj hab)
                dsimp only at hval
                omega
            · by_cases ha2 : a.val = j.val
              · simp only [w, ha2, lt_irrefl, hb1, ↓reduceDIte] at hab
                exact absurd hab.symm (hv_ne_x _)
              · simp only [w, ha1, ha2, hb1, ↓reduceDIte] at hab
                have hval := congrArg Fin.val (hv_inj hab)
                dsimp only at hval
                omega
            · by_cases ha2 : a.val = j.val <;> by_cases hb2 : b.val = j.val
              · exact Fin.ext (ha2.trans hb2.symm)
              · simp only [w, ha2, lt_irrefl, hb1, hb2, ↓reduceDIte] at hab
                exact absurd hab.symm (hv_ne_x _)
              · simp only [w, ha1, ha2, hb2, lt_irrefl, ↓reduceDIte] at hab
                exact absurd hab (hv_ne_x _)
              · simp only [w, ha1, ha2, hb1, hb2, ↓reduceDIte] at hab
                have hval := congrArg Fin.val (hv_inj hab)
                dsimp only at hval
                exact Fin.ext (by omega)

/-- An injective map `f : Fin m → Fin n` whose image spans a transitive subtournament `TT_m`. -/
def IsTransitiveEmbedding {m n : ℕ} (T : Tournament n) (f : Fin m → Fin n) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin m, i < j → T.edge (f i) (f j)

/-- **Stearns / Erdős–Moser Theorem:** every tournament on `n ≥ 2 ^ (m - 1)` vertices contains
a transitive subtournament `TT_m` of order `m`. -/
theorem exists_transitive_subtournament :
    ∀ (m : ℕ) {n : ℕ}, 2 ^ (m - 1) ≤ n → ∀ (T : Tournament n),
      ∃ f : Fin m → Fin n, IsTransitiveEmbedding T f := by
  intro m
  induction m with
  | zero =>
    intro n _ _
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ r ih =>
    intro n hn T
    cases r with
    | zero =>
      have hn1 : 1 ≤ n := by simpa using hn
      refine ⟨fun _ => ⟨0, hn1⟩, ?_, ?_⟩
      · intro a b _; exact Fin.ext (by omega)
      · intro a b hab; omega
    | succ s =>
      classical
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
      let v₀ : Fin n := ⟨0, hn_pos⟩
      let S_out : Finset (Fin n) := Finset.univ.filter (fun u => T.edge v₀ u)
      let S_in : Finset (Fin n) := Finset.univ.filter (fun u => T.edge u v₀)
      have hdisj : Disjoint S_out S_in := by
        rw [Finset.disjoint_left]
        intro u hout hin
        simp only [S_out, S_in, Finset.mem_filter, Finset.mem_univ, true_and] at hout hin
        exact T.asym v₀ u hout hin
      have hunion : S_out ∪ S_in = Finset.univ.erase v₀ := by
        ext u
        simp only [S_out, S_in, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_erase, true_and, and_true]
        constructor
        · rintro (h | h)
          · exact (T.ne_of_edge h).symm
          · exact T.ne_of_edge h
        · intro hne
          exact T.complete v₀ u hne.symm
      have hcard_sum : S_out.card + S_in.card = n - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin]
      have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by
        rw [pow_succ, Nat.mul_two]
      have hle_pow : 2 ^ s + 2 ^ s ≤ n := by simpa [hpow] using hn
      have hcase : 2 ^ s ≤ S_out.card ∨ 2 ^ s ≤ S_in.card := by omega
      rcases hcase with hout_big | hin_big
      · -- Embed `TT_{s+1}` inside `S_out`, and prepend `v₀`.
        let e : Fin S_out.card ≃ { u : Fin n // u ∈ S_out } := S_out.equivFin.symm
        let emb : Fin S_out.card → Fin n := fun i => (e i).val
        have hemb_inj : Function.Injective emb := Subtype.val_injective.comp e.injective
        rcases ih (by simpa using hout_big) (T.pullback emb hemb_inj) with ⟨g, hg_inj, hg_edge⟩
        let f : Fin (s + 2) → Fin n := fun i =>
          if h0 : i.val = 0 then v₀ else emb (g ⟨i.val - 1, by omega⟩)
        have hmem_out : ∀ k : Fin (s + 1), T.edge v₀ (emb (g k)) := fun k =>
          (Finset.mem_filter.1 (e (g k)).property).2
        refine ⟨f, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
          · exact Fin.ext (ha.trans hb.symm)
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            exact absurd (hab ▸ hmem_out _) (T.irrefl v₀)
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            exact absurd (hab.symm ▸ hmem_out _) (T.irrefl v₀)
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            have hval := congrArg Fin.val (hg_inj (hemb_inj hab))
            dsimp only at hval
            exact Fin.ext (by omega)
        · intro a b hab
          by_cases ha : a.val = 0
          · have hb : b.val ≠ 0 := by omega
            simp only [f, ha, hb, ↓reduceDIte]
            exact hmem_out _
          · have hb : b.val ≠ 0 := by omega
            simp only [f, ha, hb, ↓reduceDIte]
            exact hg_edge ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ (by show a.val - 1 < b.val - 1; omega)
      · -- Embed `TT_{s+1}` inside `S_in`, and append `v₀`.
        let e : Fin S_in.card ≃ { u : Fin n // u ∈ S_in } := S_in.equivFin.symm
        let emb : Fin S_in.card → Fin n := fun i => (e i).val
        have hemb_inj : Function.Injective emb := Subtype.val_injective.comp e.injective
        rcases ih (by simpa using hin_big) (T.pullback emb hemb_inj) with ⟨g, hg_inj, hg_edge⟩
        let f : Fin (s + 2) → Fin n := fun i =>
          if hlt : i.val < s + 1 then emb (g ⟨i.val, hlt⟩) else v₀
        have hmem_in : ∀ k : Fin (s + 1), T.edge (emb (g k)) v₀ := fun k =>
          (Finset.mem_filter.1 (e (g k)).property).2
        refine ⟨f, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.val < s + 1 <;> by_cases hb : b.val < s + 1
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            have hval := congrArg Fin.val (hg_inj (hemb_inj hab))
            dsimp only at hval
            exact Fin.ext hval
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            exact absurd (hab ▸ hmem_in _) (T.irrefl _)
          · simp only [f, ha, hb, ↓reduceDIte] at hab
            exact absurd (hab.symm ▸ hmem_in _) (T.irrefl _)
          · exact Fin.ext (by omega)
        · intro a b hab
          by_cases hb : b.val < s + 1
          · have ha : a.val < s + 1 := by omega
            simp only [f, ha, hb, ↓reduceDIte]
            exact hg_edge ⟨a.val, ha⟩ ⟨b.val, hb⟩ (by show a.val < b.val; omega)
          · have ha : a.val < s + 1 := by omega
            simp only [f, ha, hb, ↓reduceDIte]
            exact hmem_in _

/-- Every tournament on `n ≥ 4` vertices contains a transitive 3-tournament `TT_3`. -/
theorem exists_TT3_of_ge_4 {n : ℕ} (hn : 4 ≤ n) (T : Tournament n) :
    ∃ f : Fin 3 → Fin n, IsTransitiveEmbedding T f :=
  exists_transitive_subtournament 3 (by omega) T

/-- Every tournament on `n ≥ 8` vertices contains a transitive 4-tournament `TT_4`.
Directly justifies the WLOG `TT_4` symmetry-breaking in `s_2_4_9_path`. -/
theorem exists_TT4_of_ge_8 {n : ℕ} (hn : 8 ≤ n) (T : Tournament n) :
    ∃ f : Fin 4 → Fin n, IsTransitiveEmbedding T f :=
  exists_transitive_subtournament 4 (by omega) T

/-- Every tournament on `n ≥ 1` vertices has a vertex with out-degree at least `(n - 1) / 2`
(equivalently, `2 * outdeg(v) ≥ n - 1`). -/
theorem exists_outdeg_ge {n : ℕ} (hn : 1 ≤ n) (T : Tournament n) :
    open Classical in
    ∃ v : Fin n, n - 1 ≤ 2 * (Finset.univ.filter (fun u => T.edge v u)).card := by
  classical
  let outS (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun u => T.edge v u)
  let inS (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun u => T.edge u v)
  have hsum_eq : ∑ v : Fin n, (outS v).card = ∑ v : Fin n, (inS v).card := by
    have h1 : ∀ v : Fin n, (outS v).card = ∑ u : Fin n, if T.edge v u then 1 else 0 := fun v =>
      Finset.card_filter _ _
    have h2 : ∀ v : Fin n, (inS v).card = ∑ u : Fin n, if T.edge u v then 1 else 0 := fun v =>
      Finset.card_filter _ _
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hrow : ∀ v : Fin n, (outS v).card + (inS v).card = n - 1 := by
    intro v
    have hdisj : Disjoint (outS v) (inS v) := by
      rw [Finset.disjoint_left]
      intro u ho hi
      simp only [outS, inS, Finset.mem_filter, Finset.mem_univ, true_and] at ho hi
      exact T.asym v u ho hi
    have hunion : outS v ∪ inS v = Finset.univ.erase v := by
      ext u
      simp only [outS, inS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_erase, true_and, and_true]
      exact ⟨fun h => h.elim (fun h1 => (T.ne_of_edge h1).symm) T.ne_of_edge,
             fun hne => T.complete v u hne.symm⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have htot : ∑ v : Fin n, 2 * (outS v).card = n * (n - 1) := by
    calc
      ∑ v : Fin n, 2 * (outS v).card
          = ∑ v : Fin n, (outS v).card + ∑ v : Fin n, (outS v).card := by
            rw [← Finset.sum_add_distrib]; congr 1; ext v; omega
      _ = ∑ v : Fin n, (outS v).card + ∑ v : Fin n, (inS v).card := by rw [hsum_eq]
      _ = ∑ v : Fin n, ((outS v).card + (inS v).card) := by rw [← Finset.sum_add_distrib]
      _ = ∑ _v : Fin n, (n - 1) := by congr 1; ext v; exact hrow v
      _ = n * (n - 1) := by simp
  by_contra hall
  push Not at hall
  have hlt : ∑ v : Fin n, 2 * (outS v).card < ∑ _v : Fin n, (n - 1) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    · intro v _
      exact hall v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

/-- **Exact `n ≥ 10` Cube-Base Decomposition:** every tournament on `n ≥ 10` vertices contains
6 distinct vertices `f 0, ..., f 5` such that `f 0..f 3` span `TT_4` and `f 0 → f 4`,
`f 0 → f 5`, `f 4 → f 5`. Directly justifies the exact symmetry-breaking base
(`TT_4 + arc(0,4) + arc(0,5) + arc(4,5)`) of the 3 external cubes `c33A`, `c33B`, `c33C` (reported as LRAT-checked in the
companion verification archive; not shipped or pinned in this package). -/
theorem exists_TT4_and_out2_of_ge_10 {n : ℕ} (hn : 10 ≤ n) (T : Tournament n) :
    ∃ f : Fin 6 → Fin n,
      Function.Injective f ∧
      (∀ i j : Fin 4, i < j → T.edge (f ⟨i.val, by omega⟩) (f ⟨j.val, by omega⟩)) ∧
      T.edge (f 0) (f 4) ∧ T.edge (f 0) (f 5) ∧ T.edge (f 4) (f 5) := by
  classical
  rcases exists_outdeg_ge (by omega : 1 ≤ n) T with ⟨v₀, hv₀⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun u => T.edge v₀ u)
  have hScard : 5 ≤ S.card := by
    have : S.card = (open Classical in Finset.univ.filter (fun u => T.edge v₀ u)).card := by
      congr 1
    omega
  let e : Fin S.card ≃ { u : Fin n // u ∈ S } := S.equivFin.symm
  let emb : Fin S.card → Fin n := fun i => (e i).val
  have hemb_inj : Function.Injective emb := Subtype.val_injective.comp e.injective
  have hemb_out : ∀ i : Fin S.card, T.edge v₀ (emb i) := fun i =>
    (Finset.mem_filter.1 (e i).property).2
  -- Inside `S` (`|S| ≥ 5 ≥ 4`), pick a transitive `TT_3` on `g 0, g 1, g 2`.
  rcases exists_TT3_of_ge_4 (by omega : 4 ≤ S.card) (T.pullback emb hemb_inj) with
    ⟨g, hg_inj, hg_edge⟩
  -- Remaining vertices in `Fin S.card` outside `{g 0, g 1, g 2}` have cardinality `≥ 2`.
  let R : Finset (Fin S.card) := Finset.univ \ {g 0, g 1, g 2}
  have hRcard : 2 ≤ R.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle3 : ({g 0, g 1, g 2} : Finset (Fin S.card)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
    omega
  rcases Finset.one_lt_card.1 (by omega : 1 < R.card) with ⟨a, haR, b, hbR, hab_ne⟩
  have hnot_in : ∀ x ∈ R, x ≠ g 0 ∧ x ≠ g 1 ∧ x ≠ g 2 := by
    intro x hx
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  -- Orient `(a, b)` so that `p → q` in `T`.
  have hpair : ∃ p q : Fin S.card, p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ T.edge (emb p) (emb q) := by
    rcases T.complete (emb a) (emb b) (fun h => hab_ne (hemb_inj h)) with hab | hba
    · exact ⟨a, b, haR, hbR, hab_ne, hab⟩
    · exact ⟨b, a, hbR, haR, hab_ne.symm, hba⟩
  rcases hpair with ⟨p, q, hpR, hqR, hpq_ne, hpq_edge⟩
  have hp_not := hnot_in p hpR
  have hq_not := hnot_in q hqR
  let f : Fin 6 → Fin n := fun i =>
    match i with
    | ⟨0, _⟩ => v₀
    | ⟨1, _⟩ => emb (g 0)
    | ⟨2, _⟩ => emb (g 1)
    | ⟨3, _⟩ => emb (g 2)
    | ⟨4, _⟩ => emb p
    | ⟨5, _⟩ => emb q
  have hne_v₀ : ∀ x : Fin S.card, emb x ≠ v₀ := fun x hx =>
    T.irrefl v₀ (hx ▸ hemb_out x)
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (exfalso; exact hne_v₀ _ hij.symm)
      | (exfalso; exact hne_v₀ _ hij)
      | (exfalso; have h := hemb_inj hij; first
          | exact absurd (hg_inj h) (by decide)
          | exact hp_not.1 h.symm
          | exact hp_not.2.1 h.symm
          | exact hp_not.2.2 h.symm
          | exact hq_not.1 h.symm
          | exact hq_not.2.1 h.symm
          | exact hq_not.2.2 h.symm
          | exact hp_not.1 h
          | exact hp_not.2.1 h
          | exact hp_not.2.2 h
          | exact hq_not.1 h
          | exact hq_not.2.1 h
          | exact hq_not.2.2 h
          | exact hpq_ne h
          | exact hpq_ne h.symm)
  refine ⟨f, hf_inj, ?_, hemb_out p, hemb_out q, hpq_edge⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij
  all_goals first
    | (exfalso; omega)
    | exact hemb_out (g 0)
    | exact hemb_out (g 1)
    | exact hemb_out (g 2)
    | exact hg_edge 0 1 (by decide)
    | exact hg_edge 0 2 (by decide)
    | exact hg_edge 1 2 (by decide)

end RedeiAndTransitive

end TournamentEdgeColor
