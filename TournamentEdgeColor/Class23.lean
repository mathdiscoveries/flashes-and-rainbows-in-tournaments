/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.MaxLeanCore
import Mathlib.Tactic

/-!
# Complete Pure-Kernel Classification for `(2, 3)` Walks and `[2]^2` Grid Tournaments

Proves unconditionally inside the pure Lean 4 kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only):
- Every `(2, 3)`-walk-good tournament has no directed 3-cycle, hence is transitive.
- Every transitive tournament on `Fin n` is isomorphic to the canonical transitive tournament `transTourney n`.
- `walkGood_iff_gridEmbedding_2_3`: for all `n` and all `T : Tournament n`,
  `WalkGood 2 3 T ↔ HasGridEmbedding T 2 2`.
- `colorReduction_2_3 : ColorReductionHolds 2 3`.
- Exact isomorphism-class counts `[1, 1, 1, 1]` for `n = 1, 2, 3, 4` (and `0` for `n ≥ 5`).
-/

@[expose] public section

namespace TournamentEdgeColor.MaxLean

open TournamentEdgeColor

/-- The canonical transitive tournament `TT_n` on `Fin n`: `u → v` iff `u.val < v.val`. -/
def transTourney (n : ℕ) : Tournament n where
  edge u v := u.val < v.val
  irrefl _ h := lt_irrefl _ h
  asym _ _ h1 h2 := lt_asymm h1 h2
  complete _ _ hne := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)

/-- A directed 3-cycle `u → v → w → u` forbids any `(2, 3)`-walk-good colouring. -/
theorem not_walkGood_2_3_of_cycle3 {n : ℕ} {T : Tournament n} {u v w : Fin n}
    (huv : T.edge u v) (hvw : T.edge v w) (hwu : T.edge w u) :
    ¬ WalkGood 2 3 T := by
  rintro ⟨C, c, hnomono, hnorain⟩
  have h2 : ∀ {a b d : Fin n}, T.edge a b → T.edge b d → c a b ≠ c b d := by
    intro a b d hab hbd heq
    apply hnomono
    let wk : DirWalk T 2 :=
      { vert := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => d
        step := fun i => by fin_cases i <;> assumption }
    refine ⟨wk, c a b, fun i => ?_⟩
    fin_cases i
    · rfl
    · exact heq.symm
  have h12 : c u v ≠ c v w := h2 huv hvw
  have h23 : c v w ≠ c w u := h2 hvw hwu
  have h31 : c w u ≠ c u v := h2 hwu huv
  apply hnorain
  refine ⟨mkWalk3 huv hvw hwu, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h12
  · exact h31.symm
  · exact h12.symm
  · exact absurd rfl hij
  · exact h23
  · exact h31
  · exact h23.symm
  · exact absurd rfl hij

/-- Every `(2, 3)`-walk-good tournament is transitive. -/
theorem transitive_of_walkGood_2_3 {n : ℕ} {T : Tournament n} (h : WalkGood 2 3 T)
    {u v w : Fin n} (huv : T.edge u v) (hvw : T.edge v w) : T.edge u w := by
  have hne : u ≠ w := by
    rintro rfl
    exact T.asym u v huv hvw
  rcases T.complete u w hne with huw | hwu
  · exact huw
  · exact absurd h (not_walkGood_2_3_of_cycle3 huv hvw hwu)

/-- Every transitive tournament on `Fin n` is isomorphic to `transTourney n`. -/
theorem iso_transTourney_of_transitive {n : ℕ} (T : Tournament n)
    (htrans : ∀ u v w : Fin n, T.edge u v → T.edge v w → T.edge u w) :
    TourneyIso T (transTourney n) := by
  cases n with
  | zero =>
    exact ⟨Equiv.refl _, fun u => Fin.elim0 u⟩
  | succ m =>
    rcases exists_hamiltonian_path (Nat.succ_pos m) T with ⟨p⟩
    -- `p.vert : Fin (m + 1) → Fin (m + 1)` is an injective Hamiltonian path.
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
      Equiv.ofBijective p.vert ((Finite.injective_iff_bijective).1 p.inj)
    have hlt_edge : ∀ {a b : ℕ} (ha : a < m + 1) (hb : b < m + 1), a < b →
        T.edge (p.vert ⟨a, ha⟩) (p.vert ⟨b, hb⟩) := by
      intro a b ha hb hab
      induction b with
      | zero => omega
      | succ r ih =>
        by_cases har : a = r
        · subst har
          have hs := p.step ⟨a, by omega⟩
          have h1 : (⟨a, by omega⟩ : Fin m).castSucc = ⟨a, ha⟩ := Fin.ext rfl
          have h2 : (⟨a, by omega⟩ : Fin m).succ = ⟨a + 1, hb⟩ := Fin.ext rfl
          rwa [h1, h2] at hs
        · have hs := p.step ⟨r, by omega⟩
          have h1 : (⟨r, by omega⟩ : Fin m).castSucc = ⟨r, by omega⟩ := Fin.ext rfl
          have h2 : (⟨r, by omega⟩ : Fin m).succ = ⟨r + 1, hb⟩ := Fin.ext rfl
          rw [h1, h2] at hs
          exact htrans _ _ _ (ih (by omega) (by omega)) hs
    refine ⟨e, fun u v => ?_⟩
    change T.edge (p.vert u) (p.vert v) ↔ u.val < v.val
    constructor
    · intro huv
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
      · exact hlt
      · have : u = v := Fin.ext heq
        subst this
        exact absurd huv (T.irrefl _)
      · exact absurd huv (T.asym _ _ (hlt_edge v.isLt u.isLt hgt))
    · intro hlt
      exact hlt_edge u.isLt v.isLt hlt

/-- `transTourney n` embeds in `[2]^2` whenever `n ≤ 4`. -/
theorem transTourney_hasGridEmbedding_2_2 {n : ℕ} (hn : n ≤ 4) :
    HasGridEmbedding (transTourney n) 2 2 := by
  have hiso4 : TourneyIso (lexGrid 2 2) (transTourney 4) :=
    iso_transTourney_of_transitive (lexGrid 2 2) (fun _ _ _ h1 h2 => lexGrid_transitive 2 2 h1 h2)
  have hgrid4 : HasGridEmbedding (transTourney 4) 2 2 :=
    hasGridEmbedding_of_iso hiso4 (lexGrid_isGridTournament 2 2).2
  rcases hgrid4 with ⟨φ, hinj, hinc⟩
  refine ⟨fun u => φ (Fin.castLE hn u), hinj.comp (Fin.castLE_injective hn), fun u v huv => ?_⟩
  exact hinc (Fin.castLE hn u) (Fin.castLE hn v) huv

/-- **Exact `(2, 3)` Grid Classification:** for EVERY `n` and EVERY tournament `T` on `Fin n`,
`T` is `(2, 3)`-walk-good if and only if `T` embeds into `[2]^2`. -/
theorem walkGood_iff_gridEmbedding_2_3 {n : ℕ} (T : Tournament n) :
    WalkGood 2 3 T ↔ HasGridEmbedding T 2 2 := by
  constructor
  · intro hwg
    have hn4 : n ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ n := by omega
      apply not_existsAvoidingPath_5_2_3
      exact existsAvoidingWalk_implies_existsAvoidingPath
        (existsAvoidingWalk_of_le h5 ⟨T, hwg⟩)
    have hiso : TourneyIso T (transTourney n) :=
      iso_transTourney_of_transitive T (fun _ _ _ => transitive_of_walkGood_2_3 hwg)
    exact hasGridEmbedding_of_iso (tourneyIso_symm hiso) (transTourney_hasGridEmbedding_2_2 hn4)
  · intro hgrid
    exact gridEmbedding_avoidsWalk (by omega : 1 ≤ 2) hgrid

/-- **Colour Reduction holds unconditionally at `(2, 3)`.** -/
theorem colorReduction_2_3 : ColorReductionHolds 2 3 := by
  intro n T hwg
  have hgrid : HasGridEmbedding T 2 2 := (walkGood_iff_gridEmbedding_2_3 T).1 hwg
  exact gridEmbedding_avoidsWalk_fin (by omega : 1 ≤ 2) hgrid

/-- **Exact Isomorphism-Class Counts for `(2, 3)` Walks / `[2]^2` Grid Embeddings:**
for every `1 ≤ n ≤ 4`, there is exactly `1` walk-good (= grid-embeddable) tournament class on `Fin n`
(giving counts `[1, 1, 1, 1]` for `n = 1, 2, 3, 4`). -/
theorem card_walkGood_classes_2_3 {n : ℕ} (h4 : n ≤ 4) :
    Nonempty (Fin 1 ≃ { q : TourneyClass n // ClassPred (WalkGood 2 3) (fun h => walkGood_iff_of_iso h) q }) ∧
    Nat.card { q : TourneyClass n // ClassPred (WalkGood 2 3) (fun h => walkGood_iff_of_iso h) q } = 1 := by
  let P := @WalkGood 2 3 n
  let hP : ∀ {T₁ T₂ : Tournament n}, TourneyIso T₁ T₂ → (P T₁ ↔ P T₂) := fun h => walkGood_iff_of_iso h
  let f : Fin 1 → { q : TourneyClass n // ClassPred P hP q } := fun _ =>
    ⟨Quotient.mk (tourneySetoid n) (transTourney n),
     (walkGood_iff_gridEmbedding_2_3 (transTourney n)).2 (transTourney_hasGridEmbedding_2_2 h4)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b _; exact Fin.ext (by omega)
    · rintro ⟨q, hq⟩
      induction q using Quotient.ind with
      | _ T =>
        refine ⟨0, Subtype.ext ?_⟩
        exact Quotient.sound (s := tourneySetoid n)
          (tourneyIso_symm (iso_transTourney_of_transitive T (fun _ _ _ => transitive_of_walkGood_2_3 hq)))
  let eqv := Equiv.ofBijective f hbij
  exact ⟨⟨eqv⟩, by rw [Nat.card_congr eqv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- For every `n ≥ 5`, there are `0` `(2, 3)`-walk-good (and `0` `[2]^2`-embeddable) classes. -/
theorem no_walkGood_2_3_of_ge_5 {n : ℕ} (hn : 5 ≤ n) (T : Tournament n) : ¬ WalkGood 2 3 T := by
  intro hwg
  exact not_existsAvoidingPath_5_2_3
    (existsAvoidingWalk_implies_existsAvoidingPath (existsAvoidingWalk_of_le hn ⟨T, hwg⟩))

end TournamentEdgeColor.MaxLean
