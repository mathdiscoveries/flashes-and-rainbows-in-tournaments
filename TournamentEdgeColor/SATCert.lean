/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.GridLowerBound

import Mathlib.Tactic

/-!
# Exact Orientation+Colour-Equality CNF Encoding, Verified RUP Checker & Exact Threshold Bridges

Formalizes:
1. **Propositional CNF Semantics** (`Lit`, `Clause`, `CNF`, `Eval`, `SatisfiesClause`, `Satisfies`,
   `Unsat`, and injective variable-renaming invariance `unsat_mapCNF_iff`).
2. **Verified RUP (Reverse Unit Propagation) Proof Checker** (`isRUP`, `checkRUPProof`) with
   unconditional kernel soundness (`checkRUPProof_sound : checkRUPProof F proof = true → Unsat F`).
3. **Exact Palette-Free Orientation+SameColour CNF Encoding** `tourneyPathCNF n k l`
   (matching the external `fullsat.py` encoder), together with BOTH directions of equisatisfiability:
   - `avoidingPath_satisfies_cnf` & `not_existsAvoidingPath_of_unsat`: any path-avoiding
     coloured tournament on `Fin n` (over ANY colour type `C`) satisfies `tourneyPathCNF n k l`;
   - `existsAvoidingPath_of_sat`: conversely, any satisfying assignment yields an explicit
     path-avoiding coloured tournament on `Fin n`;
   - `not_existsAvoidingPath_iff_unsat_tourneyPathCNF`: exact biconditional equivalence.
4. **Exact Symmetry-Breaking Bridges** matching the encodings of 4 external certificate files
   (the companion verification archive reports these as LRAT-checked; the certificate files and their checker receipts are not shipped or pinned in this package):
   - `tourneyPathCNF_TT4 n k l` (WLOG `TT_4` on vertices `0..3`, matching `s_2_4_9_path.lrat`,
     justified unconditionally for all `n ≥ 8` by `exists_TT4_of_ge_8`);
   - `cube33A`, `cube33B`, `cube33C` (WLOG `TT_4 + arc(0,4) + arc(0,5) + arc(4,5)` with the
     3-way colour split on the 3-path `0 → 1 → 2 → 3`, matching `c33A.lrat`, `c33B.lrat`,
     `c33C.lrat`, justified unconditionally for all `n ≥ 10` by `exists_TT4_and_out2_of_ge_10`).
5. **Kernel-Exercised End-to-End RUP Refutation** on `tourneyPathCNF 3 2 2` (8-step RUP proof
   checked by pure kernel `rfl`, yielding `exact_2_2_via_rup`).
6. **Headline Exact Threshold Theorems (`t_2_4_exact`, `t_3_3_exact`, plus LRAT-exact
   `t_2_4_exact_of_tt4_rup`, `t_3_3_exact_of_cube33_rup`):**
   combining the unconditional lexicographic grid lower bounds (`lower_bound_2_4`,
   `lower_bound_3_3`) with the explicitly parameterized RUP certificate hypotheses simultaneously
   settles **Conjecture 1.7 (walks)** and **Conjecture 5.3 (paths)**:
   `t_walk(2, 4) = t_path(2, 4) = 8` and `t_walk(3, 3) = t_path(3, 3) = 9`.
-/

@[expose] public section

namespace TournamentEdgeColor

section PropositionalCNF

/-- Propositional literal over variable type `V`. -/
inductive Lit (V : Type) : Type
  | pos (v : V) : Lit V
  | neg (v : V) : Lit V
  deriving DecidableEq, Repr

/-- Logical negation of a literal. -/
def Lit.negate {V : Type} : Lit V → Lit V
  | .pos v => .neg v
  | .neg v => .pos v

theorem Lit.negate_negate {V : Type} (l : Lit V) : l.negate.negate = l := by
  cases l <;> rfl

/-- Variable renaming on a literal. -/
def Lit.mapVar {V₁ V₂ : Type} (φ : V₁ → V₂) : Lit V₁ → Lit V₂
  | .pos v => .pos (φ v)
  | .neg v => .neg (φ v)

/-- Disjunctive clause of literals. -/
abbrev Clause (V : Type) := List (Lit V)

/-- Conjunctive normal form formula. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Boolean truth assignment to variables `V`. -/
abbrev Eval (V : Type) := V → Bool

/-- Evaluate a literal under truth assignment `σ`. -/
def evalLit {V : Type} (σ : Eval V) : Lit V → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

theorem evalLit_negate {V : Type} (σ : Eval V) (l : Lit V) :
    evalLit σ l.negate = !(evalLit σ l) := by
  cases l <;> simp [Lit.negate, evalLit]

theorem evalLit_mapVar {V₁ V₂ : Type} (φ : V₁ → V₂) (σ : Eval V₂) (l : Lit V₁) :
    evalLit σ (l.mapVar φ) = evalLit (σ ∘ φ) l := by
  cases l <;> rfl

/-- Assignment `σ` satisfies clause `c` iff at least one literal of `c` evaluates to `true`. -/
def SatisfiesClause {V : Type} (σ : Eval V) (c : Clause V) : Prop :=
  ∃ l ∈ c, evalLit σ l = true

/-- Assignment `σ` satisfies CNF `F` iff it satisfies every clause in `F`. -/
def Satisfies {V : Type} (σ : Eval V) (F : CNF V) : Prop :=
  ∀ c ∈ F, SatisfiesClause σ c

/-- CNF `F` is unsatisfiable iff no truth assignment satisfies it. -/
def Unsat {V : Type} (F : CNF V) : Prop :=
  ∀ σ : Eval V, ¬ Satisfies σ F

theorem satisfies_append_iff {V : Type} (σ : Eval V) (F₁ F₂ : CNF V) :
    Satisfies σ (F₁ ++ F₂) ↔ Satisfies σ F₁ ∧ Satisfies σ F₂ := by
  unfold Satisfies
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left F₂ hc),
           fun c hc => h c (List.mem_append_right F₁ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.1 hc with hc1 | hc2
    · exact h1 c hc1
    · exact h2 c hc2

/-- Rename all variables in a CNF via `φ : V₁ → V₂` (e.g. mapping structured variables to
DIMACS `ℕ` indices). -/
def mapCNF {V₁ V₂ : Type} (φ : V₁ → V₂) (F : CNF V₁) : CNF V₂ :=
  F.map (List.map (Lit.mapVar φ))

theorem satisfies_mapCNF_of_comp {V₁ V₂ : Type} (φ : V₁ → V₂) (σ : Eval V₂) (F : CNF V₁) :
    Satisfies σ (mapCNF φ F) ↔ Satisfies (σ ∘ φ) F := by
  unfold Satisfies SatisfiesClause mapCNF
  constructor
  · intro h c hc
    rcases h (c.map (Lit.mapVar φ)) (List.mem_map_of_mem hc) with ⟨l', hl', hev⟩
    rcases List.mem_map.1 hl' with ⟨l, hl, rfl⟩
    exact ⟨l, hl, by rwa [evalLit_mapVar] at hev⟩
  · intro h c' hc'
    rcases List.mem_map.1 hc' with ⟨c, hc, rfl⟩
    rcases h c hc with ⟨l, hl, hev⟩
    exact ⟨l.mapVar φ, List.mem_map_of_mem hl, by rwa [evalLit_mapVar]⟩

/-- Injective variable renaming (such as DIMACS integer encoding) preserves unsatisfiability. -/
theorem unsat_mapCNF_iff {V₁ V₂ : Type} {φ : V₁ → V₂} (hφ : Function.Injective φ) (F : CNF V₁) :
    Unsat (mapCNF φ F) ↔ Unsat F := by
  classical
  constructor
  · intro hunsat σ hsat
    let σ' : Eval V₂ := fun v₂ =>
      if hex : ∃ v₁, φ v₁ = v₂ then σ (Classical.choose hex) else false
    have hcomp : σ' ∘ φ = σ := by
      funext v₁
      have hex : ∃ x, φ x = φ v₁ := ⟨v₁, rfl⟩
      dsimp [σ']
      simp only [hex, ↓reduceDIte]
      have hch : φ (Classical.choose hex) = φ v₁ := Classical.choose_spec hex
      rw [hφ hch]
    apply hunsat σ'
    rw [satisfies_mapCNF_of_comp, hcomp]
    exact hsat
  · intro hunsat σ hsat
    exact hunsat (σ ∘ φ) ((satisfies_mapCNF_of_comp φ σ F).1 hsat)

end PropositionalCNF

section RUPChecker

/-- Classification of a clause under a list `assign` of literals currently assumed `true`. -/
inductive ClauseStatus (V : Type) : Type
  | sat : ClauseStatus V
  | conflict : ClauseStatus V
  | unit (u : Lit V) : ClauseStatus V
  | unresolved : ClauseStatus V

/-- Classify clause `c` under assumed-true literals `assign`. -/
def classifyClause {V : Type} [DecidableEq V] (assign : List (Lit V)) (c : Clause V) :
    ClauseStatus V :=
  if c.any (fun l => decide (l ∈ assign)) then .sat
  else
    match c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | [] => .conflict
    | [u] => .unit u
    | _ :: _ :: _ => .unresolved

theorem classifyClause_ne_conflict {V : Type} [DecidableEq V]
    {σ : Eval V} {assign : List (Lit V)} {c : Clause V}
    (hassign : ∀ l ∈ assign, evalLit σ l = true)
    (hsat : SatisfiesClause σ c) :
    classifyClause assign c ≠ .conflict := by
  rcases hsat with ⟨l₀, hl₀_mem, hl₀_true⟩
  unfold classifyClause
  split
  · intro h; cases h
  · have hl₀_flt : l₀ ∈ c.filter (fun l => !(decide (l.negate ∈ assign))) := by
      rw [List.mem_filter]
      refine ⟨hl₀_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hneg
      have hnt := hassign l₀.negate hneg
      rw [evalLit_negate, hl₀_true] at hnt
      cases hnt
    cases hf : c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | nil =>
      rw [hf] at hl₀_flt
      cases hl₀_flt
    | cons a rest =>
      cases rest <;> intro h <;> cases h

theorem classifyClause_unit_sound {V : Type} [DecidableEq V]
    {σ : Eval V} {assign : List (Lit V)} {c : Clause V} {u : Lit V}
    (hassign : ∀ l ∈ assign, evalLit σ l = true)
    (hsat : SatisfiesClause σ c)
    (hunit : classifyClause assign c = .unit u) :
    evalLit σ u = true := by
  rcases hsat with ⟨l₀, hl₀_mem, hl₀_true⟩
  unfold classifyClause at hunit
  split at hunit
  · cases hunit
  · have hl₀_flt : l₀ ∈ c.filter (fun l => !(decide (l.negate ∈ assign))) := by
      rw [List.mem_filter]
      refine ⟨hl₀_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hneg
      have hnt := hassign l₀.negate hneg
      rw [evalLit_negate, hl₀_true] at hnt
      cases hnt
    cases hf : c.filter (fun l => !(decide (l.negate ∈ assign))) with
    | nil =>
      rw [hf] at hunit; cases hunit
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hf] at hunit hl₀_flt
        cases hunit
        simp only [List.mem_singleton] at hl₀_flt
        rwa [← hl₀_flt]
      | cons b rest' =>
        rw [hf] at hunit; cases hunit

/-- Outcome of one unit-propagation pass over a clause database. -/
inductive PassResult (V : Type) : Type
  | conflict : PassResult V
  | progress (assign' : List (Lit V)) : PassResult V
  | stuck : PassResult V

/-- One linear scan of unit propagation over `db`. -/
def rupPassGo {V : Type} [DecidableEq V] :
    CNF V → List (Lit V) → Bool → PassResult V
  | [], assign, true => .progress assign
  | [], _, false => .stuck
  | c :: cs, assign, changed =>
    match classifyClause assign c with
    | .sat => rupPassGo cs assign changed
    | .conflict => .conflict
    | .unit u =>
      if decide (u.negate ∈ assign) then .conflict
      else if decide (u ∈ assign) then rupPassGo cs assign changed
      else rupPassGo cs (u :: assign) true
    | .unresolved => rupPassGo cs assign changed

theorem rupPassGo_sound {V : Type} [DecidableEq V]
    {σ : Eval V} (db : CNF V) :
    ∀ (assign : List (Lit V)) (changed : Bool),
      Satisfies σ db →
      (∀ l ∈ assign, evalLit σ l = true) →
      rupPassGo db assign changed ≠ .conflict ∧
      (∀ assign', rupPassGo db assign changed = .progress assign' →
        ∀ l ∈ assign', evalLit σ l = true) := by
  induction db with
  | nil =>
    intro assign changed _ hassign
    cases changed
    · exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
    · exact ⟨(by intro h; cases h), fun assign' h => by cases h; exact hassign⟩
  | cons c cs ih =>
    intro assign changed hsat hassign
    have hc : SatisfiesClause σ c := hsat c List.mem_cons_self
    have hcs : Satisfies σ cs := fun cl hcl => hsat cl (List.mem_cons_of_mem c hcl)
    dsimp only [rupPassGo]
    cases hcls : classifyClause assign c with
    | sat => exact ih assign changed hcs hassign
    | conflict =>
      exact absurd hcls (classifyClause_ne_conflict hassign hc)
    | unresolved => exact ih assign changed hcs hassign
    | unit u =>
      have hu : evalLit σ u = true := classifyClause_unit_sound hassign hc hcls
      by_cases hneg : u.negate ∈ assign
      · have hnt := hassign u.negate hneg
        rw [evalLit_negate, hu] at hnt
        cases hnt
      · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
        by_cases hmem : u ∈ assign
        · simp only [decide_eq_true hmem, ↓reduceIte]
          exact ih assign changed hcs hassign
        · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte]
          refine ih (u :: assign) true hcs fun l hl => ?_
          rcases List.mem_cons.1 hl with rfl | hl'
          · exact hu
          · exact hassign l hl'

/-- Iterated unit propagation with bounded pass fuel. -/
def rupLoop {V : Type} [DecidableEq V] (db : CNF V) : ℕ → List (Lit V) → Bool
  | 0, _ => false
  | fuel + 1, assign =>
    match rupPassGo db assign false with
    | .conflict => true
    | .progress assign' => rupLoop db fuel assign'
    | .stuck => false

theorem rupLoop_sound {V : Type} [DecidableEq V]
    {σ : Eval V} (db : CNF V) (hsat : Satisfies σ db) :
    ∀ (fuel : ℕ) (assign : List (Lit V)),
      (∀ l ∈ assign, evalLit σ l = true) →
      rupLoop db fuel assign = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ h; cases h
  | succ fuel ih =>
    intro assign hassign hloop
    dsimp only [rupLoop] at hloop
    have ⟨hne, hprog⟩ := rupPassGo_sound db assign false hsat hassign
    cases hres : rupPassGo db assign false with
    | conflict => exact hne hres
    | stuck => rw [hres] at hloop; cases hloop
    | progress assign' =>
      rw [hres] at hloop
      exact ih assign' (hprog assign' hres) hloop

/-- Check whether `assign` directly contains a complementary pair `l` and `l.negate`. -/
def hasContradiction {V : Type} [DecidableEq V] (assign : List (Lit V)) : Bool :=
  assign.any (fun l => decide (l.negate ∈ assign))

/-- Reverse Unit Propagation (RUP) step checker: returns `true` only if assuming all literals
of `c` false leads to a unit-propagation conflict in `db`. -/
def isRUP {V : Type} [DecidableEq V] (db : CNF V) (c : Clause V) : Bool :=
  let init := c.map Lit.negate
  if hasContradiction init then true
  else rupLoop db (db.length + 1) init

/-- **Soundness of a Single RUP Step:** if `isRUP db c = true`, then every model of `db`
also satisfies `c`. -/
theorem isRUP_sound {V : Type} [DecidableEq V] {db : CNF V} {c : Clause V}
    (hrup : isRUP db c = true) :
    ∀ σ : Eval V, Satisfies σ db → SatisfiesClause σ c := by
  intro σ hsat
  by_contra hnot
  have hall_false : ∀ l ∈ c, evalLit σ l = false := by
    intro l hl
    cases hev : evalLit σ l
    · rfl
    · exact absurd ⟨l, hl, hev⟩ hnot
  have hinit : ∀ l ∈ c.map Lit.negate, evalLit σ l = true := by
    intro l hl
    rcases List.mem_map.1 hl with ⟨l0, hl0, rfl⟩
    rw [evalLit_negate, hall_false l0 hl0]
    rfl
  unfold isRUP at hrup
  dsimp only at hrup
  split at hrup
  · rename_i hcontra
    unfold hasContradiction at hcontra
    rw [List.any_eq_true] at hcontra
    rcases hcontra with ⟨l, hl_mem, hneg_dec⟩
    have hneg_mem : l.negate ∈ c.map Lit.negate := of_decide_eq_true hneg_dec
    have h1 := hinit l hl_mem
    have h2 := hinit l.negate hneg_mem
    rw [evalLit_negate, h1] at h2
    cases h2
  · exact rupLoop_sound db hsat (db.length + 1) (c.map Lit.negate) hinit hrup

/-- **Verified RUP Unsatisfiability Proof Checker:** checks a sequence of RUP-derived clauses
culminating in the empty clause `[]`. -/
def checkRUPProof {V : Type} [DecidableEq V] : CNF V → List (Clause V) → Bool
  | _, [] => false
  | db, c :: cs =>
    if isRUP db c then
      if c.isEmpty then true
      else checkRUPProof (c :: db) cs
    else false

/-- **Soundness of `checkRUPProof`:** any accepted RUP proof certifies `Unsat F`. -/
theorem checkRUPProof_sound {V : Type} [DecidableEq V] :
    ∀ (F : CNF V) (proof : List (Clause V)),
      checkRUPProof F proof = true → Unsat F := by
  intro F proof
  induction proof generalizing F with
  | nil =>
    intro h; cases h
  | cons c cs ih =>
    intro hchk σ hsat
    dsimp only [checkRUPProof] at hchk
    split at hchk
    · rename_i hrup
      have hcsat : SatisfiesClause σ c := isRUP_sound hrup σ hsat
      split at hchk
      · rename_i hempty
        cases c with
        | nil =>
          rcases hcsat with ⟨l, hl, _⟩
          cases hl
        | cons _ _ => cases hempty
      · have hsat' : Satisfies σ (c :: F) := fun cl hcl => by
          rcases List.mem_cons.1 hcl with rfl | hmem
          · exact hcsat
          · exact hsat cl hmem
        exact ih (c :: F) hchk σ hsat'
    · cases hchk

end RUPChecker

section TourneyCNFEncoding

/-- Variables of the palette-free tournament orientation + colour-equality CNF encoding
(matching the external `fullsat.py` encoder):
- `orient u v` (`u < v`): arc orientation `u → v` (false means `v → u`);
- `same e₁ e₂` (`e₁ < e₂`): undirected edges `e₁` and `e₂` receive the same colour. -/
inductive TourneyVar : Type
  | orient (u v : ℕ) : TourneyVar
  | same (e₁ e₂ : ℕ) : TourneyVar
  deriving DecidableEq, Repr

/-- Canonical base-`n` code of the unordered pair `{u, v}`. -/
def pairCode (n u v : ℕ) : ℕ :=
  min u v * n + max u v

theorem pairCode_comm (n u v : ℕ) : pairCode n u v = pairCode n v u := by
  unfold pairCode
  rw [min_comm, max_comm]

theorem pairCode_div_mod {n u v : ℕ} (huv : u < v) (hvn : v < n) :
    pairCode n u v / n = u ∧ pairCode n u v % n = v := by
  unfold pairCode
  have hmin : min u v = u := min_eq_left (le_of_lt huv)
  have hmax : max u v = v := max_eq_right (le_of_lt huv)
  rw [hmin, hmax]
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.mul_comm u n, Nat.mul_add_div hn, Nat.div_eq_of_lt hvn, Nat.add_zero]
  · rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hvn]

theorem pairCode_eq_iff {n u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ < n) (hv₁ : v₁ < n) (hu₂ : u₂ < n) (hv₂ : v₂ < n)
    (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂) :
    pairCode n u₁ v₁ = pairCode n u₂ v₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have h1 : min u₁ v₁ < max u₁ v₁ := by omega
    have h2 : min u₂ v₂ < max u₂ v₂ := by omega
    have hm1 : max u₁ v₁ < n := by omega
    have hm2 : max u₂ v₂ < n := by omega
    have hdm1 : (min u₁ v₁ * n + max u₁ v₁) / n = min u₁ v₁ ∧
        (min u₁ v₁ * n + max u₁ v₁) % n = max u₁ v₁ := by
      have hn : 0 < n := by omega
      exact ⟨by rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hm1, Nat.add_zero],
             by rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]⟩
    have hdm2 : (min u₂ v₂ * n + max u₂ v₂) / n = min u₂ v₂ ∧
        (min u₂ v₂ * n + max u₂ v₂) % n = max u₂ v₂ := by
      have hn : 0 < n := by omega
      exact ⟨by rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hm2, Nat.add_zero],
             by rw [Nat.mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hm2]⟩
    unfold pairCode at heq
    have hmin_eq : min u₁ v₁ = min u₂ v₂ := by rw [← hdm1.1, heq, hdm2.1]
    have hmax_eq : max u₁ v₁ = max u₂ v₂ := by rw [← hdm1.2, heq, hdm2.2]
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pairCode_comm n u₁ v₁

/-- List of canonical edge codes `pairCode n u v` for all `0 ≤ u < v < n`. -/
def edgeCodes (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter (fun v => decide (u < v))).map fun v => pairCode n u v

theorem mem_edgeCodes_iff {n e : ℕ} :
    e ∈ edgeCodes n ↔ ∃ u v : ℕ, u < v ∧ v < n ∧ e = pairCode n u v := by
  unfold edgeCodes
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u, _, v, ⟨hv, huv⟩, rfl⟩
    exact ⟨u, v, huv, hv, rfl⟩
  · rintro ⟨u, v, huv, hv, rfl⟩
    exact ⟨u, by omega, v, ⟨hv, huv⟩, rfl⟩

theorem pairCode_mem_edgeCodes {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    pairCode n u v ∈ edgeCodes n := by
  rw [mem_edgeCodes_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨u, v, hlt, hv, rfl⟩
  · exact ⟨v, u, hgt, hu, pairCode_comm n u v⟩

/-- Literal asserting directed arc `u → v` (for `u ≠ v`). -/
def arcLit (u v : ℕ) : Lit TourneyVar :=
  if u < v then .pos (.orient u v) else .neg (.orient v u)

/-- Negated arc literal `¬(u → v)`. -/
def notArcLit (u v : ℕ) : Lit TourneyVar :=
  (arcLit u v).negate

/-- Literal asserting edges `e₁` and `e₂` have the same colour. -/
def sameLit (e₁ e₂ : ℕ) : Lit TourneyVar :=
  .pos (.same (min e₁ e₂) (max e₁ e₂))

/-- Literal asserting edges `e₁` and `e₂` have distinct colours. -/
def notSameLit (e₁ e₂ : ℕ) : Lit TourneyVar :=
  .neg (.same (min e₁ e₂) (max e₁ e₂))

/-- Equivalence-relation transitivity clauses on `same` for all triples `a < b < c` in
`edgeCodes n`. -/
def transClauses (n : ℕ) : CNF TourneyVar :=
  (edgeCodes n).flatMap fun a =>
    (edgeCodes n).flatMap fun b =>
      if a < b then
        (edgeCodes n).flatMap fun c =>
          if b < c then
            [ [.neg (.same a b), .neg (.same b c), .pos (.same a c)],
              [.neg (.same a b), .neg (.same a c), .pos (.same b c)],
              [.neg (.same b c), .neg (.same a c), .pos (.same a b)] ]
          else []
      else []

/-- All pairwise-distinct vertex lists of length `r` in `{0, ..., n - 1}`. -/
def distinctSeqs (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | r + 1 =>
    (distinctSeqs n r).flatMap fun seq =>
      ((List.range n).filter (fun v => !(decide (v ∈ seq)))).map fun v => v :: seq

theorem mem_distinctSeqs_iff {n r : ℕ} {seq : List ℕ} :
    seq ∈ distinctSeqs n r ↔ seq.length = r ∧ seq.Nodup ∧ ∀ x ∈ seq, x < n := by
  induction r generalizing seq with
  | zero =>
    simp only [distinctSeqs, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    simp only [distinctSeqs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨tl, htl, v, ⟨hv, hv_not⟩, rfl⟩
      rcases ih.1 htl with ⟨hlen, hnd, hlt⟩
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hv_not, hnd⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hv
      · exact hlt x hx'
    · rintro ⟨hlen, hnd, hlt⟩
      cases seq with
      | nil => simp at hlen
      | cons v tl =>
        rcases List.nodup_cons.1 hnd with ⟨hv_not, hnd_tl⟩
        refine ⟨tl, ih.2 ⟨by simpa using hlen, hnd_tl, fun x hx => hlt x (List.mem_cons_of_mem v hx)⟩,
          v, ⟨hlt v List.mem_cons_self, hv_not⟩, rfl⟩

/-- Negated arc literals along a vertex sequence `[v₀, v₁, ..., v_m]`. -/
def pathArcNegLits : List ℕ → Clause TourneyVar
  | [] => []
  | [_] => []
  | u :: v :: rest => notArcLit u v :: pathArcNegLits (v :: rest)

/-- Consecutive undirected edge codes along a vertex sequence `[v₀, v₁, ..., v_m]`. -/
def pathEdges (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | u :: v :: rest => pairCode n u v :: pathEdges n (v :: rest)

/-- Adjacent `¬same` literals along an edge-code list `[e₀, e₁, ..., e_{k-1}]`. -/
def adjNotSameLits : List ℕ → Clause TourneyVar
  | [] => []
  | [_] => []
  | e₁ :: e₂ :: rest => notSameLit e₁ e₂ :: adjNotSameLits (e₂ :: rest)

/-- All-pairs `same` literals along an edge-code list `[e₀, e₁, ..., e_{l-1}]`. -/
def pairSameLits : List ℕ → Clause TourneyVar
  | [] => []
  | e :: rest => rest.map (fun e' => sameLit e e') ++ pairSameLits rest

theorem mem_pathArcNegLits_iff {seq : List ℕ} {lit : Lit TourneyVar} :
    lit ∈ pathArcNegLits seq ↔
      ∃ (i : ℕ) (h : i + 1 < seq.length), lit = notArcLit seq[i] seq[i + 1] := by
  induction seq with
  | nil => simp [pathArcNegLits]
  | cons u tl ih =>
    cases tl with
    | nil => simp [pathArcNegLits]
    | cons v rest =>
      simp only [pathArcNegLits, List.mem_cons]
      rw [ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ j =>
          exact Or.inr ⟨j, by simp only [List.length_cons] at hi ⊢; omega, rfl⟩

theorem length_pathEdges (n : ℕ) (seq : List ℕ) :
    (pathEdges n seq).length = seq.length - 1 := by
  induction seq with
  | nil => rfl
  | cons u tl ih =>
    cases tl with
    | nil => rfl
    | cons v rest =>
      simp only [pathEdges, List.length_cons] at ih ⊢
      omega

theorem getElem_pathEdges (n : ℕ) (seq : List ℕ) (i : ℕ) (h : i < (pathEdges n seq).length) :
    (pathEdges n seq)[i] = pairCode n (seq[i]'(by rw [length_pathEdges] at h; omega))
      (seq[i + 1]'(by rw [length_pathEdges] at h; omega)) := by
  induction seq generalizing i with
  | nil => simp [pathEdges] at h
  | cons u tl ih =>
    cases tl with
    | nil => simp [pathEdges] at h
    | cons v rest =>
      cases i with
      | zero => rfl
      | succ j =>
        exact ih j (by simpa [pathEdges] using h)

theorem mem_adjNotSameLits_iff {es : List ℕ} {lit : Lit TourneyVar} :
    lit ∈ adjNotSameLits es ↔
      ∃ (i : ℕ) (h : i + 1 < es.length), lit = notSameLit es[i] es[i + 1] := by
  induction es with
  | nil => simp [adjNotSameLits]
  | cons e₁ tl ih =>
    cases tl with
    | nil => simp [adjNotSameLits]
    | cons e₂ rest =>
      simp only [adjNotSameLits, List.mem_cons]
      rw [ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ j =>
          exact Or.inr ⟨j, by simp only [List.length_cons] at hi ⊢; omega, rfl⟩

theorem mem_pairSameLits_iff {es : List ℕ} {lit : Lit TourneyVar} :
    lit ∈ pairSameLits es ↔
      ∃ (a b : ℕ) (hab : a < b) (hb : b < es.length), lit = sameLit es[a] es[b] := by
  induction es with
  | nil => simp [pairSameLits]
  | cons e tl ih =>
    simp only [pairSameLits, List.mem_append, List.mem_map]
    rw [ih]
    constructor
    · rintro (⟨e', he', rfl⟩ | ⟨a, b, hab, hb, rfl⟩)
      · rcases List.mem_iff_getElem.1 he' with ⟨j, hj, rfl⟩
        exact ⟨0, j + 1, Nat.succ_pos j, by simp only [List.length_cons]; omega, rfl⟩
      · exact ⟨a + 1, b + 1, Nat.succ_lt_succ hab, by simp only [List.length_cons]; omega, rfl⟩
    · rintro ⟨a, b, hab, hb, rfl⟩
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ j =>
          left
          refine ⟨tl[j]'(by simp only [List.length_cons] at hb; omega),
            List.getElem_mem _, rfl⟩
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          right
          exact ⟨a', b', by omega, by simp only [List.length_cons] at hb; omega, rfl⟩

/-- No-monochromatic-path clause for a vertex sequence `seq`. -/
def monoPathClause (n : ℕ) (seq : List ℕ) : Clause TourneyVar :=
  pathArcNegLits seq ++ adjNotSameLits (pathEdges n seq)

/-- No-rainbow-path clause for a vertex sequence `seq`. -/
def rainbowPathClause (n : ℕ) (seq : List ℕ) : Clause TourneyVar :=
  pathArcNegLits seq ++ pairSameLits (pathEdges n seq)

/-- All no-monochromatic-`k`-path clauses on `n` vertices. -/
def noMonoPathClauses (n k : ℕ) : CNF TourneyVar :=
  (distinctSeqs n (k + 1)).map (monoPathClause n)

/-- All no-rainbow-`l`-path clauses on `n` vertices. -/
def noRainbowPathClauses (n l : ℕ) : CNF TourneyVar :=
  (distinctSeqs n (l + 1)).map (rainbowPathClause n)

/-- **Exact Palette-Free Tournament Path CNF** `tourneyPathCNF n k l` (matching the external
`fullsat.py` encoder): satisfiable iff there exists an `n`-vertex tournament and an edge colouring
(over SOME colour set) avoiding monochromatic directed `k`-paths and rainbow directed `l`-paths. -/
def tourneyPathCNF (n k l : ℕ) : CNF TourneyVar :=
  transClauses n ++ noMonoPathClauses n k ++ noRainbowPathClauses n l

/-- Canonical undirected colour lookup induced by `(T, c)` on edge code `e`. -/
noncomputable def undirColor {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C)
    (e : ℕ) : Option C :=
  open Classical in
  if h1 : e / n < n then
    if h2 : e % n < n then
      let u : Fin n := ⟨e / n, h1⟩
      let v : Fin n := ⟨e % n, h2⟩
      some (if T.edge u v then c u v else c v u)
    else none
  else none

theorem undirColor_pairCode {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C)
    {u v : Fin n} (huv : T.edge u v) :
    undirColor T c (pairCode n u.val v.val) = some (c u v) := by
  classical
  have hne : u.val ≠ v.val := Fin.val_ne_of_ne (T.ne_of_edge huv)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdm := pairCode_div_mod hlt v.isLt
    unfold undirColor
    simp only [hdm.1, hdm.2, u.isLt, v.isLt, ↓reduceDIte]
    have heu : (⟨u.val, u.isLt⟩ : Fin n) = u := rfl
    have hev : (⟨v.val, v.isLt⟩ : Fin n) = v := rfl
    simp [huv]
  · rw [pairCode_comm]
    have hdm := pairCode_div_mod hgt u.isLt
    unfold undirColor
    simp only [hdm.1, hdm.2, u.isLt, v.isLt, ↓reduceDIte]
    have hnot : ¬ T.edge v u := T.asym u v huv
    simp [hnot]

/-- Canonical truth assignment `tourneyEval T c` induced by an edge-coloured tournament `(T, c)`. -/
noncomputable def tourneyEval {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C) :
    Eval TourneyVar :=
  open Classical in
  fun var => match var with
    | .orient u v =>
      if hu : u < n then
        if hv : v < n then decide (T.edge ⟨u, hu⟩ ⟨v, hv⟩) else false
      else false
    | .same e₁ e₂ =>
      decide (undirColor T c e₁ = undirColor T c e₂)

theorem evalLit_arcLit_tourneyEval {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C)
    {u v : Fin n} (hne : u ≠ v) :
    evalLit (tourneyEval T c) (arcLit u.val v.val) = true ↔ T.edge u v := by
  classical
  have hne' : u.val ≠ v.val := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · simp [arcLit, hlt, evalLit, tourneyEval, u.isLt, v.isLt]
  · have hnot : ¬ u.val < v.val := by omega
    simp only [arcLit, hnot, ↓reduceIte, evalLit, tourneyEval, v.isLt, u.isLt, ↓reduceDIte,
      Bool.not_eq_true', decide_eq_false_iff_not]
    exact T.not_edge_iff_edge_symm hne.symm

theorem evalLit_notArcLit_tourneyEval {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C)
    {u v : Fin n} (hne : u ≠ v) :
    evalLit (tourneyEval T c) (notArcLit u.val v.val) = true ↔ ¬ T.edge u v := by
  unfold notArcLit
  rw [evalLit_negate, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, evalLit_arcLit_tourneyEval T c hne]

theorem evalLit_sameLit_tourneyEval {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C)
    (e₁ e₂ : ℕ) :
    evalLit (tourneyEval T c) (sameLit e₁ e₂) = true ↔ undirColor T c e₁ = undirColor T c e₂ := by
  classical
  unfold sameLit evalLit tourneyEval
  simp only [decide_eq_true_eq]
  rcases le_total e₁ e₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle, eq_comm]

theorem evalLit_notSameLit_tourneyEval {n : ℕ} {C : Type*} (T : Tournament n) (c : Fin n → Fin n → C)
    (e₁ e₂ : ℕ) :
    evalLit (tourneyEval T c) (notSameLit e₁ e₂) = true ↔
      undirColor T c e₁ ≠ undirColor T c e₂ := by
  have h : notSameLit e₁ e₂ = (sameLit e₁ e₂).negate := rfl
  rw [h, evalLit_negate, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, evalLit_sameLit_tourneyEval]

/-- **Forward Encoding Soundness:** every `(k, l)`-path-avoiding coloured tournament `(T, c)`
on `Fin n` (over ANY colour type `C`) induces a satisfying assignment of `tourneyPathCNF n k l`. -/
theorem avoidingPath_satisfies_cnf {n k l : ℕ} {C : Type*} (hk : 1 ≤ k)
    (T : Tournament n) (c : Fin n → Fin n → C) (hav : AvoidsPath k l T c) :
    Satisfies (tourneyEval T c) (tourneyPathCNF n k l) := by
  classical
  intro cl hcl
  unfold tourneyPathCNF at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (hcl_trans | hcl_mono) | hcl_rain
  · -- Transitivity clauses
    unfold transClauses at hcl_trans
    simp only [List.mem_flatMap] at hcl_trans
    rcases hcl_trans with ⟨a, _, b, _, hrest⟩
    split at hrest
    · simp only [List.mem_flatMap] at hrest
      rcases hrest with ⟨e, _, hcl'⟩
      split at hcl'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
        rcases hcl' with rfl | rfl | rfl
        · by_cases h1 : undirColor T c a = undirColor T c b
          · by_cases h2 : undirColor T c b = undirColor T c e
            · refine ⟨.pos (.same a e), by simp, ?_⟩
              simp [evalLit, tourneyEval, h1.trans h2]
            · refine ⟨.neg (.same b e), by simp, ?_⟩
              simp [evalLit, tourneyEval, h2]
          · refine ⟨.neg (.same a b), by simp, ?_⟩
            simp [evalLit, tourneyEval, h1]
        · by_cases h1 : undirColor T c a = undirColor T c b
          · by_cases h2 : undirColor T c a = undirColor T c e
            · refine ⟨.pos (.same b e), by simp, ?_⟩
              simp [evalLit, tourneyEval, h1.symm.trans h2]
            · refine ⟨.neg (.same a e), by simp, ?_⟩
              simp [evalLit, tourneyEval, h2]
          · refine ⟨.neg (.same a b), by simp, ?_⟩
            simp [evalLit, tourneyEval, h1]
        · by_cases h1 : undirColor T c b = undirColor T c e
          · by_cases h2 : undirColor T c a = undirColor T c e
            · refine ⟨.pos (.same a b), by simp, ?_⟩
              simp [evalLit, tourneyEval, h2.trans h1.symm]
            · refine ⟨.neg (.same a e), by simp, ?_⟩
              simp [evalLit, tourneyEval, h2]
          · refine ⟨.neg (.same b e), by simp, ?_⟩
            simp [evalLit, tourneyEval, h1]
      · cases hcl'
    · cases hrest
  · -- No-monochromatic-k-path clauses
    unfold noMonoPathClauses at hcl_mono
    rcases List.mem_map.1 hcl_mono with ⟨seq, hseq_mem, rfl⟩
    rcases mem_distinctSeqs_iff.1 hseq_mem with ⟨hlen, hnd, hlt⟩
    by_contra hunsat_cl
    have hvert_lt : ∀ i : Fin (k + 1), seq[i.val]'(by omega) < n := fun i =>
      hlt _ (List.getElem_mem _)
    let vert : Fin (k + 1) → Fin n := fun i => ⟨seq[i.val]'(by omega), hvert_lt i⟩
    have hinj : Function.Injective vert := by
      intro a b hab
      have hval : seq[a.val]'(by omega) = seq[b.val]'(by omega) := congrArg Fin.val hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hval)
    have hstep : ∀ i : Fin k, T.edge (vert i.castSucc) (vert i.succ) := by
      intro i
      have hne : vert i.castSucc ≠ vert i.succ := fun h => by
        have := congrArg Fin.val (hinj h)
        simp [Fin.castSucc, Fin.succ] at this
      by_contra hnot_edge
      apply hunsat_cl
      refine ⟨notArcLit (vert i.castSucc).val (vert i.succ).val, ?_,
        (evalLit_notArcLit_tourneyEval T c hne).2 hnot_edge⟩
      unfold monoPathClause
      apply List.mem_append_left
      rw [mem_pathArcNegLits_iff]
      exact ⟨i.val, by omega, rfl⟩
    let p : DirPath T k := ⟨⟨vert, hstep⟩, hinj⟩
    apply hav.1
    rw [hasMonoPath_iff_adj hk]
    refine ⟨p, fun i hi => ?_⟩
    have he1 : T.edge (vert ⟨i, by omega⟩) (vert ⟨i + 1, by omega⟩) := hstep ⟨i, by omega⟩
    have he2 : T.edge (vert ⟨i + 1, by omega⟩) (vert ⟨i + 2, by omega⟩) := hstep ⟨i + 1, hi⟩
    by_contra hcol_ne
    apply hunsat_cl
    let e1 := pairCode n (vert ⟨i, by omega⟩).val (vert ⟨i + 1, by omega⟩).val
    let e2 := pairCode n (vert ⟨i + 1, by omega⟩).val (vert ⟨i + 2, by omega⟩).val
    have hne_undir : undirColor T c e1 ≠ undirColor T c e2 := by
      rw [undirColor_pairCode T c he1, undirColor_pairCode T c he2]
      exact fun h => hcol_ne (Option.some.inj h)
    refine ⟨notSameLit e1 e2, ?_, (evalLit_notSameLit_tourneyEval T c e1 e2).2 hne_undir⟩
    unfold monoPathClause
    apply List.mem_append_right
    rw [mem_adjNotSameLits_iff]
    have hlen_pe : (pathEdges n seq).length = k := by rw [length_pathEdges]; omega
    refine ⟨i, by omega, ?_⟩
    rw [getElem_pathEdges n seq i (by omega), getElem_pathEdges n seq (i + 1) (by omega)]
  · -- No-rainbow-l-path clauses
    unfold noRainbowPathClauses at hcl_rain
    rcases List.mem_map.1 hcl_rain with ⟨seq, hseq_mem, rfl⟩
    rcases mem_distinctSeqs_iff.1 hseq_mem with ⟨hlen, hnd, hlt⟩
    by_contra hunsat_cl
    have hvert_lt : ∀ i : Fin (l + 1), seq[i.val]'(by omega) < n := fun i =>
      hlt _ (List.getElem_mem _)
    let vert : Fin (l + 1) → Fin n := fun i => ⟨seq[i.val]'(by omega), hvert_lt i⟩
    have hinj : Function.Injective vert := by
      intro a b hab
      have hval : seq[a.val]'(by omega) = seq[b.val]'(by omega) := congrArg Fin.val hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hval)
    have hstep : ∀ i : Fin l, T.edge (vert i.castSucc) (vert i.succ) := by
      intro i
      have hne : vert i.castSucc ≠ vert i.succ := fun h => by
        have := congrArg Fin.val (hinj h)
        simp [Fin.castSucc, Fin.succ] at this
      by_contra hnot_edge
      apply hunsat_cl
      refine ⟨notArcLit (vert i.castSucc).val (vert i.succ).val, ?_,
        (evalLit_notArcLit_tourneyEval T c hne).2 hnot_edge⟩
      unfold rainbowPathClause
      apply List.mem_append_left
      rw [mem_pathArcNegLits_iff]
      exact ⟨i.val, by omega, rfl⟩
    let p : DirPath T l := ⟨⟨vert, hstep⟩, hinj⟩
    apply hav.2
    refine ⟨p, fun a b hab hcol_eq => ?_⟩
    have hpair : ∀ (x y : Fin l), x.val < y.val →
        c (p.vert x.castSucc) (p.vert x.succ) = c (p.vert y.castSucc) (p.vert y.succ) → False := by
      intro x y hxy hxyeq
      apply hunsat_cl
      let e1 := pairCode n (vert x.castSucc).val (vert x.succ).val
      let e2 := pairCode n (vert y.castSucc).val (vert y.succ).val
      have heq_undir : undirColor T c e1 = undirColor T c e2 := by
        rw [undirColor_pairCode T c (hstep x), undirColor_pairCode T c (hstep y), hxyeq]
      refine ⟨sameLit e1 e2, ?_, (evalLit_sameLit_tourneyEval T c e1 e2).2 heq_undir⟩
      unfold rainbowPathClause
      apply List.mem_append_right
      rw [mem_pairSameLits_iff]
      have hlen_pe : (pathEdges n seq).length = l := by rw [length_pathEdges]; omega
      refine ⟨x.val, y.val, hxy, by omega, ?_⟩
      rw [getElem_pathEdges n seq x.val (by omega), getElem_pathEdges n seq y.val (by omega)]
      rfl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
    · exact hpair a b hlt' hcol_eq
    · exact hpair b a hgt' hcol_eq.symm

/-- **Unsatisfiability Implies Non-Existence of Any Path-Avoiding Coloured Tournament:**
if `tourneyPathCNF n k l` is UNSAT, then NO tournament on `n` vertices admits a
`(k, l)`-path-avoiding colouring over ANY colour set. -/
theorem not_existsAvoidingPath_of_unsat {n k l : ℕ} (hk : 1 ≤ k)
    (hunsat : Unsat (tourneyPathCNF n k l)) : ¬ ExistsAvoidingPath n k l := by
  rintro ⟨T, C, c, hc⟩
  exact hunsat (tourneyEval T c) (avoidingPath_satisfies_cnf hk T c hc)

/-- **Converse Encoding Soundness:** any satisfying assignment of `tourneyPathCNF n k l`
constructs an explicit `n`-vertex tournament and edge colouring avoiding monochromatic
directed `k`-paths and rainbow directed `l`-paths. (Rules out vacuous/over-constrained CNF bugs!) -/
theorem existsAvoidingPath_of_sat {n k l : ℕ} (hk : 1 ≤ k)
    (hsat : ∃ σ : Eval TourneyVar, Satisfies σ (tourneyPathCNF n k l)) :
    ExistsAvoidingPath n k l := by
  rcases hsat with ⟨σ, hσ⟩
  -- 1. Build the tournament `T` from the `orient` variables.
  let T : Tournament n :=
    { edge := fun u v =>
        (u.val < v.val ∧ σ (.orient u.val v.val) = true) ∨
        (v.val < u.val ∧ σ (.orient v.val u.val) = false)
      irrefl := fun u h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      asym := fun u v h1 h2 => by
        rcases h1 with ⟨hlt1, ht1⟩ | ⟨hgt1, hf1⟩ <;>
        rcases h2 with ⟨hlt2, ht2⟩ | ⟨hgt2, hf2⟩
        · omega
        · rw [ht1] at hf2; cases hf2
        · rw [hf1] at ht2; cases ht2
        · omega
      complete := fun u v huv => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
        · cases h : σ (.orient u.val v.val)
          · exact Or.inr (Or.inr ⟨hlt, rfl⟩)
          · exact Or.inl (Or.inl ⟨hlt, rfl⟩)
        · cases h : σ (.orient v.val u.val)
          · exact Or.inl (Or.inr ⟨hgt, rfl⟩)
          · exact Or.inr (Or.inl ⟨hgt, rfl⟩) }
  have harc_false : ∀ {u v : Fin n}, T.edge u v →
      evalLit σ (notArcLit u.val v.val) = false := by
    intro u v huv
    rcases huv with ⟨hlt, ht⟩ | ⟨hgt, hf⟩
    · simp [notArcLit, arcLit, hlt, Lit.negate, evalLit, ht]
    · have hnot : ¬ u.val < v.val := by omega
      simp [notArcLit, arcLit, hnot, Lit.negate, evalLit, hf]
  -- 2. Build the equivalence relation `R` on edge codes `{ e // e ∈ edgeCodes n }`.
  let EdgeSub := { e : ℕ // e ∈ edgeCodes n }
  let R : EdgeSub → EdgeSub → Prop := fun a b =>
    a = b ∨ (a.val < b.val ∧ σ (.same a.val b.val) = true) ∨
            (b.val < a.val ∧ σ (.same b.val a.val) = true)
  have htrans_cl : ∀ {a b e : ℕ}, a ∈ edgeCodes n → b ∈ edgeCodes n → e ∈ edgeCodes n →
      a < b → b < e →
      (σ (.same a b) = true → σ (.same b e) = true → σ (.same a e) = true) ∧
      (σ (.same a b) = true → σ (.same a e) = true → σ (.same b e) = true) ∧
      (σ (.same b e) = true → σ (.same a e) = true → σ (.same a b) = true) := by
    intro a b e ha hb he hab hbe
    have hmem_tri : ∀ cl ∈ [ [.neg (.same a b), .neg (.same b e), .pos (.same a e)],
                             [.neg (.same a b), .neg (.same a e), .pos (.same b e)],
                             [.neg (.same b e), .neg (.same a e), .pos (.same a b)] ],
        cl ∈ tourneyPathCNF n k l := by
      intro cl hcl
      unfold tourneyPathCNF
      simp only [List.mem_append]
      left; left
      unfold transClauses
      simp only [List.mem_flatMap]
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hab, ↓reduceIte, List.mem_flatMap]
      refine ⟨e, he, ?_⟩
      simp only [hbe, ↓reduceIte]
      exact hcl
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      rcases hσ [.neg (.same a b), .neg (.same b e), .pos (.same a e)]
          (hmem_tri _ (by simp)) with ⟨lit, hlit, hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · simp [evalLit, h1] at hev
      · simp [evalLit, h2] at hev
      · simpa [evalLit] using hev
    · intro h1 h2
      rcases hσ [.neg (.same a b), .neg (.same a e), .pos (.same b e)]
          (hmem_tri _ (by simp)) with ⟨lit, hlit, hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · simp [evalLit, h1] at hev
      · simp [evalLit, h2] at hev
      · simpa [evalLit] using hev
    · intro h1 h2
      rcases hσ [.neg (.same b e), .neg (.same a e), .pos (.same a b)]
          (hmem_tri _ (by simp)) with ⟨lit, hlit, hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · simp [evalLit, h1] at hev
      · simp [evalLit, h2] at hev
      · simpa [evalLit] using hev
  have hR_equiv : Equivalence R := by
    refine ⟨fun x => Or.inl rfl, fun h => ?_, @fun x y z hxy hyz => ?_⟩
    · rcases h with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
    · rcases hxy with rfl | ⟨h1, he1⟩ | ⟨h1, he1⟩
      · exact hyz
      · rcases hyz with rfl | ⟨h2, he2⟩ | ⟨h2, he2⟩
        · exact Or.inr (Or.inl ⟨h1, he1⟩)
        · exact Or.inr (Or.inl ⟨lt_trans h1 h2,
            (htrans_cl x.property y.property z.property h1 h2).1 he1 he2⟩)
        · rcases lt_trichotomy x.val z.val with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hlt,
              (htrans_cl x.property z.property y.property hlt h2).2.2 he2 he1⟩)
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr (Or.inr ⟨hgt,
              (htrans_cl z.property x.property y.property hgt h1).2.2 he1 he2⟩)
      · rcases hyz with rfl | ⟨h2, he2⟩ | ⟨h2, he2⟩
        · exact Or.inr (Or.inr ⟨h1, he1⟩)
        · rcases lt_trichotomy x.val z.val with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hlt,
              (htrans_cl y.property x.property z.property h1 hlt).2.1 he1 he2⟩)
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr (Or.inr ⟨hgt,
              (htrans_cl y.property z.property x.property h2 hgt).2.1 he2 he1⟩)
        · exact Or.inr (Or.inr ⟨lt_trans h2 h1,
            (htrans_cl z.property y.property x.property h2 h1).1 he2 he1⟩)
  -- 3. Define colour type `Option (Quotient ⟨R, hR_equiv⟩)` and colouring `c`.
  let S : Setoid EdgeSub := ⟨R, hR_equiv⟩
  let C : Type := Option (Quotient S)
  let c : Fin n → Fin n → C := fun u v =>
    if hne : u.val ≠ v.val then
      some (Quotient.mk S ⟨pairCode n u.val v.val, pairCode_mem_edgeCodes u.isLt v.isLt hne⟩)
    else none
  have hcol_eq_iff : ∀ {u₁ v₁ u₂ v₂ : Fin n}, (h1 : u₁.val ≠ v₁.val) → (h2 : u₂.val ≠ v₂.val) →
      pairCode n u₁.val v₁.val ≠ pairCode n u₂.val v₂.val →
      (c u₁ v₁ = c u₂ v₂ ↔ evalLit σ (sameLit (pairCode n u₁.val v₁.val) (pairCode n u₂.val v₂.val)) = true) := by
    intro u₁ v₁ u₂ v₂ h1 h2 hne_code
    dsimp only [c]
    split_ifs
    rw [Option.some.injEq]
    constructor
    · intro hq
      have hrel : R ⟨pairCode n u₁.val v₁.val, pairCode_mem_edgeCodes u₁.isLt v₁.isLt h1⟩
          ⟨pairCode n u₂.val v₂.val, pairCode_mem_edgeCodes u₂.isLt v₂.isLt h2⟩ :=
        Quotient.exact (s := S) hq
      rcases hrel with heq | ⟨hlt, ht⟩ | ⟨hgt, ht⟩
      · exact absurd (congrArg Subtype.val heq) hne_code
      · simp [sameLit, evalLit, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), ht]
      · simp [sameLit, evalLit, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), ht]
    · intro hev
      apply Quotient.sound (s := S)
      rcases lt_or_gt_of_ne hne_code with hlt | hgt
      · simp only [sameLit, evalLit, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hev
        exact Or.inr (Or.inl ⟨hlt, hev⟩)
      · simp only [sameLit, evalLit, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hev
        exact Or.inr (Or.inr ⟨hgt, hev⟩)
  -- Helper: vertices of a `DirPath T m` yield a list in `distinctSeqs n (m + 1)`.
  have path_to_seq : ∀ {m : ℕ} (p : DirPath T m),
      (List.ofFn (fun i : Fin (m + 1) => (p.vert i).val)) ∈ distinctSeqs n (m + 1) := by
    intro m p
    rw [mem_distinctSeqs_iff]
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro i j heq
      simp only [List.getElem_ofFn] at heq
      have hfin : (⟨i.val, by simpa using i.isLt⟩ : Fin (m + 1)) =
          ⟨j.val, by simpa using j.isLt⟩ := p.inj (Fin.ext heq)
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      exact Fin.ext hval
    · intro x hx
      rcases List.mem_ofFn.1 hx with ⟨i, rfl⟩
      exact (p.vert i).isLt
  refine ⟨T, C, c, ?_, ?_⟩
  · -- Prove `¬ HasMonoPath T c k`.
    rw [hasMonoPath_iff_adj hk]
    rintro ⟨p, hadj⟩
    let seq := List.ofFn (fun i : Fin (k + 1) => (p.vert i).val)
    have hcl_mem : monoPathClause n seq ∈ tourneyPathCNF n k l := by
      unfold tourneyPathCNF
      simp only [List.mem_append]
      left; right
      unfold noMonoPathClauses
      exact List.mem_map_of_mem (path_to_seq p)
    rcases hσ _ hcl_mem with ⟨lit, hlit, hev⟩
    unfold monoPathClause at hlit
    rcases List.mem_append.1 hlit with harc | hsame
    · rcases mem_pathArcNegLits_iff.1 harc with ⟨i, hi, rfl⟩
      have hi' : i < k := by simp only [seq, List.length_ofFn] at hi; omega
      have hstep := p.step ⟨i, hi'⟩
      have hf : evalLit σ (notArcLit (p.vert ⟨i, by omega⟩).val (p.vert ⟨i + 1, by omega⟩).val) = false := by
        simpa [Fin.castSucc, Fin.succ] using harc_false hstep
      simp only [seq, List.getElem_ofFn] at hev
      rw [hf] at hev; cases hev
    · rcases mem_adjNotSameLits_iff.1 hsame with ⟨i, hi, rfl⟩
      have hlen_pe : (pathEdges n seq).length = k := by rw [length_pathEdges]; simp [seq]
      have hi1 : i + 1 < k := by omega
      rw [getElem_pathEdges n seq i (by omega), getElem_pathEdges n seq (i + 1) (by omega)] at hev
      simp only [seq, List.getElem_ofFn] at hev
      have hne1 : (p.vert ⟨i, by omega⟩).val ≠ (p.vert ⟨i + 1, by omega⟩).val :=
        Fin.val_ne_of_ne (T.ne_of_edge (p.step ⟨i, by omega⟩))
      have hne2 : (p.vert ⟨i + 1, by omega⟩).val ≠ (p.vert ⟨i + 2, by omega⟩).val :=
        Fin.val_ne_of_ne (T.ne_of_edge (p.step ⟨i + 1, hi1⟩))
      have hne_code : pairCode n (p.vert ⟨i, by omega⟩).val (p.vert ⟨i + 1, by omega⟩).val ≠
          pairCode n (p.vert ⟨i + 1, by omega⟩).val (p.vert ⟨i + 2, by omega⟩).val := by
        rw [ne_eq, pairCode_eq_iff (p.vert _).isLt (p.vert _).isLt (p.vert _).isLt (p.vert _).isLt hne1 hne2]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hne1 h1
        · have := congrArg Fin.val (p.inj (Fin.ext h1))
          dsimp only at this; omega
      have hsame_true : evalLit σ (sameLit (pairCode n (p.vert ⟨i, by omega⟩).val (p.vert ⟨i + 1, by omega⟩).val)
          (pairCode n (p.vert ⟨i + 1, by omega⟩).val (p.vert ⟨i + 2, by omega⟩).val)) = true :=
        (hcol_eq_iff hne1 hne2 hne_code).1 (hadj i hi1)
      have hneg : evalLit σ (notSameLit (pairCode n (p.vert ⟨i, by omega⟩).val (p.vert ⟨i + 1, by omega⟩).val)
          (pairCode n (p.vert ⟨i + 1, by omega⟩).val (p.vert ⟨i + 2, by omega⟩).val)) = false := by
        change evalLit σ (sameLit _ _).negate = false
        rw [evalLit_negate, hsame_true]; rfl
      rw [hneg] at hev; cases hev
  · -- Prove `¬ HasRainbowPath T c l`.
    rintro ⟨p, hrb⟩
    let seq := List.ofFn (fun i : Fin (l + 1) => (p.vert i).val)
    have hcl_mem : rainbowPathClause n seq ∈ tourneyPathCNF n k l := by
      unfold tourneyPathCNF
      simp only [List.mem_append]
      right
      unfold noRainbowPathClauses
      exact List.mem_map_of_mem (path_to_seq p)
    rcases hσ _ hcl_mem with ⟨lit, hlit, hev⟩
    unfold rainbowPathClause at hlit
    rcases List.mem_append.1 hlit with harc | hsame
    · rcases mem_pathArcNegLits_iff.1 harc with ⟨i, hi, rfl⟩
      have hi' : i < l := by simp only [seq, List.length_ofFn] at hi; omega
      have hstep := p.step ⟨i, hi'⟩
      have hf : evalLit σ (notArcLit (p.vert ⟨i, by omega⟩).val (p.vert ⟨i + 1, by omega⟩).val) = false := by
        simpa [Fin.castSucc, Fin.succ] using harc_false hstep
      simp only [seq, List.getElem_ofFn] at hev
      rw [hf] at hev; cases hev
    · rcases mem_pairSameLits_iff.1 hsame with ⟨a, b, hab, hb, rfl⟩
      have hlen_pe : (pathEdges n seq).length = l := by rw [length_pathEdges]; simp [seq]
      have hb' : b < l := by omega
      have ha' : a < l := by omega
      rw [getElem_pathEdges n seq a (by omega), getElem_pathEdges n seq b (by omega)] at hev
      simp only [seq, List.getElem_ofFn] at hev
      have hne1 : (p.vert ⟨a, by omega⟩).val ≠ (p.vert ⟨a + 1, by omega⟩).val :=
        Fin.val_ne_of_ne (T.ne_of_edge (p.step ⟨a, ha'⟩))
      have hne2 : (p.vert ⟨b, by omega⟩).val ≠ (p.vert ⟨b + 1, by omega⟩).val :=
        Fin.val_ne_of_ne (T.ne_of_edge (p.step ⟨b, hb'⟩))
      have hne_code : pairCode n (p.vert ⟨a, by omega⟩).val (p.vert ⟨a + 1, by omega⟩).val ≠
          pairCode n (p.vert ⟨b, by omega⟩).val (p.vert ⟨b + 1, by omega⟩).val := by
        rw [ne_eq, pairCode_eq_iff (p.vert _).isLt (p.vert _).isLt (p.vert _).isLt (p.vert _).isLt hne1 hne2]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · have := congrArg Fin.val (p.inj (Fin.ext h1))
          dsimp only at this; omega
        · have := congrArg Fin.val (p.inj (Fin.ext h1))
          dsimp only at this; omega
      have hcol_eq := (hcol_eq_iff hne1 hne2 hne_code).2 hev
      exact hrb ⟨a, ha'⟩ ⟨b, hb'⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega) hcol_eq

/-- **Exact Equisatisfiability Biconditional:**
a `(k, l)`-path-avoiding edge-coloured tournament on `Fin n` exists over some colour set
iff `tourneyPathCNF n k l` is satisfiable. -/
theorem existsAvoidingPath_iff_sat_tourneyPathCNF {n k l : ℕ} (hk : 1 ≤ k) :
    ExistsAvoidingPath n k l ↔ ∃ σ : Eval TourneyVar, Satisfies σ (tourneyPathCNF n k l) :=
  ⟨fun ⟨T, _, c, hc⟩ => ⟨tourneyEval T c, avoidingPath_satisfies_cnf hk T c hc⟩,
   existsAvoidingPath_of_sat hk⟩

/-- **Exact Unsatisfiability Biconditional:**
NO tournament on `Fin n` avoids `(k, l)` for paths (over ANY colour set)
iff `tourneyPathCNF n k l` is UNSAT. -/
theorem not_existsAvoidingPath_iff_unsat_tourneyPathCNF {n k l : ℕ} (hk : 1 ≤ k) :
    ¬ ExistsAvoidingPath n k l ↔ Unsat (tourneyPathCNF n k l) := by
  rw [existsAvoidingPath_iff_sat_tourneyPathCNF hk]
  unfold Unsat
  push Not
  rfl

end TourneyCNFEncoding

section SymmetryBreakingAndCubes

/-- Extend any injection `f : Fin m → Fin n` (`m ≤ n`) to a permutation `e : Fin n ≃ Fin n`
mapping `⟨i, _⟩` to `f i` for all `i : Fin m`. -/
theorem extend_inj_to_equiv {m n : ℕ} (hmn : m ≤ n) (f : Fin m → Fin n)
    (hf : Function.Injective f) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin m, e ⟨i.val, by omega⟩ = f i := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < m)
  let B : Finset (Fin n) := Finset.univ.image f
  have hAcard : A.card = m := by
    have hA_eq : A = Finset.univ.image (Fin.castLE hmn) := by
      ext x
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [hA_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hmn),
      Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let Ac : Finset (Fin n) := Finset.univ \ A
  let Bc : Finset (Fin n) := Finset.univ \ B
  have hcard_c : Ac.card = Bc.card := by
    simp only [Ac, Bc, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      hAcard, hBcard]
  let eqc : ↥Ac ≃ ↥Bc := Ac.equivFin.trans ((Fin.castOrderIso hcard_c).toEquiv.trans Bc.equivFin.symm)
  let fwd : Fin n → Fin n := fun x =>
    if hx : x.val < m then f ⟨x.val, hx⟩
    else (eqc ⟨x, by simp [Ac, A, hx]⟩).val
  have hfwd_inj : Function.Injective fwd := by
    intro x y hxy
    by_cases hx : x.val < m <;> by_cases hy : y.val < m
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      have := congrArg Fin.val (hf hxy)
      dsimp only at this
      exact Fin.ext this
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      have hmemB : f ⟨x.val, hx⟩ ∈ B := Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hnotB : (eqc ⟨y, by simp [Ac, A, hy]⟩).val ∉ B := by
        have hp := (eqc ⟨y, by simp [Ac, A, hy]⟩).property
        simp only [Bc, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
        exact hp
      exact absurd (hxy ▸ hmemB) hnotB
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      have hmemB : f ⟨y.val, hy⟩ ∈ B := Finset.mem_image_of_mem f (Finset.mem_univ _)
      have hnotB : (eqc ⟨x, by simp [Ac, A, hx]⟩).val ∉ B := by
        have hp := (eqc ⟨x, by simp [Ac, A, hx]⟩).property
        simp only [Bc, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
        exact hp
      exact absurd (hxy.symm ▸ hmemB) hnotB
    · simp only [fwd, hx, hy, ↓reduceDIte] at hxy
      have hsub := eqc.injective (Subtype.ext hxy)
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective fwd ((Finite.injective_iff_bijective).1 hfwd_inj), fun i => ?_⟩
  simp [fwd, i.isLt]

/-- The 6 unit clauses fixing a transitive `TT_4` on vertices `0, 1, 2, 3` (matching `fullsat.py`). -/
def tt4Clauses : CNF TourneyVar :=
  [ [arcLit 0 1], [arcLit 0 2], [arcLit 0 3],
    [arcLit 1 2], [arcLit 1 3], [arcLit 2 3] ]

/-- `tourneyPathCNF n k l` augmented with WLOG `TT_4` symmetry breaking on vertices `0..3`
(matching `s_2_4_9_path.cnf`). -/
def tourneyPathCNF_TT4 (n k l : ℕ) : CNF TourneyVar :=
  tourneyPathCNF n k l ++ tt4Clauses

/-- **Soundness of WLOG `TT_4` Symmetry Breaking (`n ≥ 8`):**
if `tourneyPathCNF_TT4 n k l` is UNSAT for `n ≥ 8, k ≥ 1`, then NO `n`-vertex tournament
avoids `(k, l)` for paths. -/
theorem not_existsAvoidingPath_of_unsat_TT4 {n k l : ℕ} (hn : 8 ≤ n) (hk : 1 ≤ k)
    (hunsat : Unsat (tourneyPathCNF_TT4 n k l)) : ¬ ExistsAvoidingPath n k l := by
  rintro ⟨T, C, c, hc⟩
  rcases exists_TT4_of_ge_8 hn T with ⟨f, hf_inj, hf_edge⟩
  rcases extend_inj_to_equiv (by omega : 4 ≤ n) f hf_inj with ⟨e, he⟩
  let T' : Tournament n := T.pullback e e.injective
  let c' : Fin n → Fin n → C := fun u v => c (e u) (e v)
  have hc' : AvoidsPath k l T' c' := (avoidsPath_iso T c e).2 hc
  apply hunsat (tourneyEval T' c')
  rw [tourneyPathCNF_TT4, satisfies_append_iff]
  refine ⟨avoidingPath_satisfies_cnf hk T' c' hc', ?_⟩
  intro cl hcl
  have hedge : ∀ (i j : Fin 4), i < j →
      T'.edge ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := fun i j hij => by
    change T.edge (e ⟨i.val, by omega⟩) (e ⟨j.val, by omega⟩)
    rw [he i, he j]
    exact hf_edge i j hij
  simp only [tt4Clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨arcLit 0 1, by simp, (evalLit_arcLit_tourneyEval T' c'
      (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (by intro h; simp at h)).2 (hedge 0 1 (by decide))⟩
  · exact ⟨arcLit 0 2, by simp, (evalLit_arcLit_tourneyEval T' c'
      (u := ⟨0, by omega⟩) (v := ⟨2, by omega⟩) (by intro h; simp at h)).2 (hedge 0 2 (by decide))⟩
  · exact ⟨arcLit 0 3, by simp, (evalLit_arcLit_tourneyEval T' c'
      (u := ⟨0, by omega⟩) (v := ⟨3, by omega⟩) (by intro h; simp at h)).2 (hedge 0 3 (by decide))⟩
  · exact ⟨arcLit 1 2, by simp, (evalLit_arcLit_tourneyEval T' c'
      (u := ⟨1, by omega⟩) (v := ⟨2, by omega⟩) (by intro h; simp at h)).2 (hedge 1 2 (by decide))⟩
  · exact ⟨arcLit 1 3, by simp, (evalLit_arcLit_tourneyEval T' c'
      (u := ⟨1, by omega⟩) (v := ⟨3, by omega⟩) (by intro h; simp at h)).2 (hedge 1 3 (by decide))⟩
  · exact ⟨arcLit 2 3, by simp, (evalLit_arcLit_tourneyEval T' c'
      (u := ⟨2, by omega⟩) (v := ⟨3, by omega⟩) (by intro h; simp at h)).2 (hedge 2 3 (by decide))⟩

/-- Exact symmetry-breaking base for `(3, 3)` on `n ≥ 10` vertices: `TT_4` on `0..3` plus
`0 → 4`, `0 → 5`, `4 → 5` (matching `B="arc:0,4 arc:0,5 arc:4,5"` in `chain33.sh`). -/
def cube33Base : CNF TourneyVar :=
  tt4Clauses ++ [ [arcLit 0 4], [arcLit 0 5], [arcLit 4 5] ]

/-- Cube A for `(3, 3)` paths (`c33A.cnf`): `same(0,1 | 1,2)`. -/
def cube33A (n : ℕ) : CNF TourneyVar :=
  tourneyPathCNF n 3 3 ++ cube33Base ++ [[sameLit (pairCode n 0 1) (pairCode n 1 2)]]

/-- Cube B for `(3, 3)` paths (`c33B.cnf`): `same(1,2 | 2,3)`. -/
def cube33B (n : ℕ) : CNF TourneyVar :=
  tourneyPathCNF n 3 3 ++ cube33Base ++ [[sameLit (pairCode n 1 2) (pairCode n 2 3)]]

/-- Cube C for `(3, 3)` paths (`c33C.cnf`): `same(0,1 | 2,3)`. -/
def cube33C (n : ℕ) : CNF TourneyVar :=
  tourneyPathCNF n 3 3 ++ cube33Base ++ [[sameLit (pairCode n 0 1) (pairCode n 2 3)]]

/-- **Soundness of the 3-Way `(3, 3)` Cube-and-Conquer Split (`n ≥ 10`):**
if `cube33A n`, `cube33B n`, and `cube33C n` are all UNSAT for `n ≥ 10`, then NO `n`-vertex
tournament avoids `(3, 3)` for paths. -/
theorem not_existsAvoidingPath_of_unsat_cube33 {n : ℕ} (hn : 10 ≤ n)
    (hA : Unsat (cube33A n)) (hB : Unsat (cube33B n)) (hC : Unsat (cube33C n)) :
    ¬ ExistsAvoidingPath n 3 3 := by
  rintro ⟨T, C, c, hc⟩
  rcases exists_TT4_and_out2_of_ge_10 hn T with ⟨f, hf_inj, hf_tt4, hf04, hf05, hf45⟩
  rcases extend_inj_to_equiv (by omega : 6 ≤ n) f hf_inj with ⟨e, he⟩
  let T' : Tournament n := T.pullback e e.injective
  let c' : Fin n → Fin n → C := fun u v => c (e u) (e v)
  have hc' : AvoidsPath 3 3 T' c' := (avoidsPath_iso T c e).2 hc
  have hbase : Satisfies (tourneyEval T' c') (tourneyPathCNF n 3 3 ++ cube33Base) := by
    rw [satisfies_append_iff]
    refine ⟨avoidingPath_satisfies_cnf (by omega) T' c' hc', ?_⟩
    have hedge_tt4 : ∀ (i j : Fin 4), i < j →
        T'.edge ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := fun i j hij => by
      change T.edge (e ⟨i.val, by omega⟩) (e ⟨j.val, by omega⟩)
      have hi := he ⟨i.val, by omega⟩
      have hj := he ⟨j.val, by omega⟩
      rw [hi, hj]
      exact hf_tt4 i j hij
    have h04 : T'.edge ⟨0, by omega⟩ ⟨4, by omega⟩ := by
      change T.edge (e ⟨0, by omega⟩) (e ⟨4, by omega⟩)
      rw [he ⟨0, by omega⟩, he ⟨4, by omega⟩]; exact hf04
    have h05 : T'.edge ⟨0, by omega⟩ ⟨5, by omega⟩ := by
      change T.edge (e ⟨0, by omega⟩) (e ⟨5, by omega⟩)
      rw [he ⟨0, by omega⟩, he ⟨5, by omega⟩]; exact hf05
    have h45 : T'.edge ⟨4, by omega⟩ ⟨5, by omega⟩ := by
      change T.edge (e ⟨4, by omega⟩) (e ⟨5, by omega⟩)
      rw [he ⟨4, by omega⟩, he ⟨5, by omega⟩]; exact hf45
    intro cl hcl
    simp only [cube33Base, tt4Clauses, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨arcLit 0 1, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) (by intro h; simp at h)).2 (hedge_tt4 0 1 (by decide))⟩
    · exact ⟨arcLit 0 2, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨0, by omega⟩) (v := ⟨2, by omega⟩) (by intro h; simp at h)).2 (hedge_tt4 0 2 (by decide))⟩
    · exact ⟨arcLit 0 3, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨0, by omega⟩) (v := ⟨3, by omega⟩) (by intro h; simp at h)).2 (hedge_tt4 0 3 (by decide))⟩
    · exact ⟨arcLit 1 2, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨1, by omega⟩) (v := ⟨2, by omega⟩) (by intro h; simp at h)).2 (hedge_tt4 1 2 (by decide))⟩
    · exact ⟨arcLit 1 3, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨1, by omega⟩) (v := ⟨3, by omega⟩) (by intro h; simp at h)).2 (hedge_tt4 1 3 (by decide))⟩
    · exact ⟨arcLit 2 3, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨2, by omega⟩) (v := ⟨3, by omega⟩) (by intro h; simp at h)).2 (hedge_tt4 2 3 (by decide))⟩
    · exact ⟨arcLit 0 4, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨0, by omega⟩) (v := ⟨4, by omega⟩) (by intro h; simp at h)).2 h04⟩
    · exact ⟨arcLit 0 5, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨0, by omega⟩) (v := ⟨5, by omega⟩) (by intro h; simp at h)).2 h05⟩
    · exact ⟨arcLit 4 5, by simp, (evalLit_arcLit_tourneyEval T' c'
        (u := ⟨4, by omega⟩) (v := ⟨5, by omega⟩) (by intro h; simp at h)).2 h45⟩
  -- Since `0 → 1 → 2 → 3` is a directed 3-path in `T'` and `(T', c')` has no rainbow 3-path,
  -- at least one of the 3 edge pairs `(0,1)|(1,2)`, `(1,2)|(2,3)`, `(0,1)|(2,3)` shares a colour.
  have e01 : T'.edge ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    change T.edge (e ⟨0, by omega⟩) (e ⟨1, by omega⟩)
    rw [he ⟨0, by omega⟩, he ⟨1, by omega⟩]; exact hf_tt4 0 1 (by decide)
  have e12 : T'.edge ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    change T.edge (e ⟨1, by omega⟩) (e ⟨2, by omega⟩)
    rw [he ⟨1, by omega⟩, he ⟨2, by omega⟩]; exact hf_tt4 1 2 (by decide)
  have e23 : T'.edge ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    change T.edge (e ⟨2, by omega⟩) (e ⟨3, by omega⟩)
    rw [he ⟨2, by omega⟩, he ⟨3, by omega⟩]; exact hf_tt4 2 3 (by decide)
  let p3 : DirPath T' 3 :=
    mkPath3 e01 e12 e23 (by intro h; simp at h) (by intro h; simp at h) (by intro h; simp at h)
  have hnot_all_diff :
      c' ⟨0, by omega⟩ ⟨1, by omega⟩ = c' ⟨1, by omega⟩ ⟨2, by omega⟩ ∨
      c' ⟨1, by omega⟩ ⟨2, by omega⟩ = c' ⟨2, by omega⟩ ⟨3, by omega⟩ ∨
      c' ⟨0, by omega⟩ ⟨1, by omega⟩ = c' ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    by_contra h
    push Not at h
    rcases h with ⟨h12, h23, h13⟩
    apply hc'.2
    refine ⟨p3, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h12
    · exact h13
    · exact Ne.symm h12
    · exact absurd rfl hij
    · exact h23
    · exact Ne.symm h13
    · exact Ne.symm h23
    · exact absurd rfl hij
  rcases hnot_all_diff with h12 | h23 | h13
  · apply hA (tourneyEval T' c')
    rw [cube33A, satisfies_append_iff]
    refine ⟨hbase, fun cl hcl => ?_⟩
    simp only [List.mem_singleton] at hcl
    subst hcl
    refine ⟨sameLit (pairCode n 0 1) (pairCode n 1 2), by simp, ?_⟩
    rw [evalLit_sameLit_tourneyEval,
      undirColor_pairCode T' c' e01, undirColor_pairCode T' c' e12, h12]
  · apply hB (tourneyEval T' c')
    rw [cube33B, satisfies_append_iff]
    refine ⟨hbase, fun cl hcl => ?_⟩
    simp only [List.mem_singleton] at hcl
    subst hcl
    refine ⟨sameLit (pairCode n 1 2) (pairCode n 2 3), by simp, ?_⟩
    rw [evalLit_sameLit_tourneyEval,
      undirColor_pairCode T' c' e12, undirColor_pairCode T' c' e23, h23]
  · apply hC (tourneyEval T' c')
    rw [cube33C, satisfies_append_iff]
    refine ⟨hbase, fun cl hcl => ?_⟩
    simp only [List.mem_singleton] at hcl
    subst hcl
    refine ⟨sameLit (pairCode n 0 1) (pairCode n 2 3), by simp, ?_⟩
    rw [evalLit_sameLit_tourneyEval,
      undirColor_pairCode T' c' e01, undirColor_pairCode T' c' e23, h13]

end SymmetryBreakingAndCubes

section KernelRUPTests

/-- Concrete 8-step RUP refutation of `tourneyPathCNF 3 2 2` (exercising the entire verified
CNF + RUP proof-checker pipeline inside the pure Lean 4 kernel). -/
def rupProof_3_2_2 : List (Clause TourneyVar) :=
  [ [.neg (.orient 0 1), .neg (.orient 1 2)],
    [.neg (.orient 0 2), .pos (.orient 1 2)],
    [.pos (.orient 0 1), .neg (.orient 0 2)],
    [.neg (.orient 1 2), .pos (.orient 0 2)],
    [.pos (.orient 0 2), .neg (.orient 0 1)],
    [.pos (.orient 1 2), .pos (.orient 0 1)],
    [.pos (.orient 0 1)],
    [] ]

/-- Pure-kernel RUP verification of `tourneyPathCNF 3 2 2` (zero `native_decide`). -/
theorem rup_check_3_2_2 : checkRUPProof (tourneyPathCNF 3 2 2) rupProof_3_2_2 = true := rfl

/-- End-to-end kernel proof of `t_walk(2, 2) = t_path(2, 2) = 2` via `checkRUPProof_sound`. -/
theorem exact_2_2_via_rup :
    IsExactWalkThreshold 2 2 2 ∧ IsExactPathThreshold 2 2 2 ∧
      t_walk 2 2 = 2 ∧ t_path 2 2 = 2 :=
  exact_both_of_walk_lower_path_upper lower_bound_2_2.1
    (not_existsAvoidingPath_of_unsat (by omega)
      (checkRUPProof_sound (tourneyPathCNF 3 2 2) rupProof_3_2_2 rup_check_3_2_2))

end KernelRUPTests

section HeadlineTheorems

/-- **Headline Theorem (`t(2, 4) = 8`, UNSAT form):**
combining the unconditional `[2]^3` lexicographic grid lower bound (`lower_bound_2_4`) with
`Unsat (tourneyPathCNF 9 2 4)` settles BOTH Conjecture 1.7 (walks) and Conjecture 5.3 (paths):
`t_walk(2, 4) = t_path(2, 4) = 8`. -/
theorem t_2_4_exact_of_unsat (h_unsat_2_4 : Unsat (tourneyPathCNF 9 2 4)) :
    IsExactWalkThreshold 2 4 8 ∧ IsExactPathThreshold 2 4 8 ∧
      t_walk 2 4 = 8 ∧ t_path 2 4 = 8 :=
  exact_both_of_walk_lower_path_upper lower_bound_2_4.1
    (not_existsAvoidingPath_of_unsat (by omega) h_unsat_2_4)

/-- **Headline Theorem (`t(2, 4) = 8`, RUP Certificate Form):**
given a verified RUP refutation of `tourneyPathCNF 9 2 4`, both `t_walk(2, 4) = 8`
(Conjecture 1.7) and `t_path(2, 4) = 8` (Conjecture 5.3) hold. -/
theorem t_2_4_exact (h_rup_2_4 : ∃ proof, checkRUPProof (tourneyPathCNF 9 2 4) proof = true) :
    IsExactWalkThreshold 2 4 8 ∧ IsExactPathThreshold 2 4 8 ∧
      t_walk 2 4 = 8 ∧ t_path 2 4 = 8 := by
  rcases h_rup_2_4 with ⟨proof, hproof⟩
  exact t_2_4_exact_of_unsat (checkRUPProof_sound _ proof hproof)

/-- **Headline Theorem (`t(2, 4) = 8`, Exact `TT_4` Symmetry-Broken RUP Form):**
matches the encoding of the external single-SAT proof `s_2_4_9_path.lrat`
(the companion verification archive reports it as LRAT-checked; the certificate file and its checker receipt are not shipped or pinned in this package),
using the unconditional `exists_TT4_of_ge_8` reduction. -/
theorem t_2_4_exact_of_tt4_rup
    (h_rup_tt4 : ∃ proof, checkRUPProof (tourneyPathCNF_TT4 9 2 4) proof = true) :
    IsExactWalkThreshold 2 4 8 ∧ IsExactPathThreshold 2 4 8 ∧
      t_walk 2 4 = 8 ∧ t_path 2 4 = 8 := by
  rcases h_rup_tt4 with ⟨proof, hproof⟩
  exact exact_both_of_walk_lower_path_upper lower_bound_2_4.1
    (not_existsAvoidingPath_of_unsat_TT4 (by omega) (by omega) (checkRUPProof_sound _ proof hproof))

/-- **Headline Theorem (`t(3, 3) = 9`, UNSAT form):**
combining the unconditional `[3]^2` lexicographic grid lower bound (`lower_bound_3_3`) with
`Unsat (tourneyPathCNF 10 3 3)` settles BOTH Conjecture 1.7 (walks) and Conjecture 5.3 (paths):
`t_walk(3, 3) = t_path(3, 3) = 9`. -/
theorem t_3_3_exact_of_unsat (h_unsat_3_3 : Unsat (tourneyPathCNF 10 3 3)) :
    IsExactWalkThreshold 3 3 9 ∧ IsExactPathThreshold 3 3 9 ∧
      t_walk 3 3 = 9 ∧ t_path 3 3 = 9 :=
  exact_both_of_walk_lower_path_upper lower_bound_3_3.1
    (not_existsAvoidingPath_of_unsat (by omega) h_unsat_3_3)

/-- **Headline Theorem (`t(3, 3) = 9`, RUP Certificate Form):**
given a verified RUP refutation of `tourneyPathCNF 10 3 3`, both `t_walk(3, 3) = 9`
(Conjecture 1.7) and `t_path(3, 3) = 9` (Conjecture 5.3) hold. -/
theorem t_3_3_exact (h_rup_3_3 : ∃ proof, checkRUPProof (tourneyPathCNF 10 3 3) proof = true) :
    IsExactWalkThreshold 3 3 9 ∧ IsExactPathThreshold 3 3 9 ∧
      t_walk 3 3 = 9 ∧ t_path 3 3 = 9 := by
  rcases h_rup_3_3 with ⟨proof, hproof⟩
  exact t_3_3_exact_of_unsat (checkRUPProof_sound _ proof hproof)

/-- **Headline Theorem (`t(3, 3) = 9`, Exact 3-Cube RUP Form):**
matches the encodings of the three external cube proofs `c33A.lrat`, `c33B.lrat`,
`c33C.lrat` (the companion verification archive reports these as LRAT-checked; the certificate files and their checker receipts are not shipped or pinned in this package),
using the unconditional `exists_TT4_and_out2_of_ge_10`
and 3-way colour-split reduction. -/
theorem t_3_3_exact_of_cube33_rup
    (h_rup_A : ∃ proof, checkRUPProof (cube33A 10) proof = true)
    (h_rup_B : ∃ proof, checkRUPProof (cube33B 10) proof = true)
    (h_rup_C : ∃ proof, checkRUPProof (cube33C 10) proof = true) :
    IsExactWalkThreshold 3 3 9 ∧ IsExactPathThreshold 3 3 9 ∧
      t_walk 3 3 = 9 ∧ t_path 3 3 = 9 := by
  rcases h_rup_A with ⟨pA, hpA⟩
  rcases h_rup_B with ⟨pB, hpB⟩
  rcases h_rup_C with ⟨pC, hpC⟩
  exact exact_both_of_walk_lower_path_upper lower_bound_3_3.1
    (not_existsAvoidingPath_of_unsat_cube33 (by omega)
      (checkRUPProof_sound _ pA hpA)
      (checkRUPProof_sound _ pB hpB)
      (checkRUPProof_sound _ pC hpC))

end HeadlineTheorems

end TournamentEdgeColor
