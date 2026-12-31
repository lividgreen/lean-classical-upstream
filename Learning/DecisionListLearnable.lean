module

public import CslibFrontier.MachineLearning.StatisticalQuery.Basic
public import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
public import CslibFrontier.MachineLearning.StatisticalQuery.Dimension
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Nodup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# One-decision lists are learnable from statistical queries

The class of **1-decision lists** over `n` Boolean features (Rivest 1987) and a statistical query
learner for it in the model of Kearns (1998, Definition 3), as formalized by `cslib-frontier`:
`Cslib.MachineLearning.StatisticalQuery.Learns`.

A 1-decision list is a finite list of rules, each testing one literal (a feature or its negation)
and outputting a bit, together with a default bit; it outputs the bit of the first rule whose
literal is true, and the default if there is none.

The learner is the greedy covering method of Rivest, run on statistical queries (Kearns 1998,
§6.1).
At each round it asks, for every rule whose literal is not yet used, for the probability of
the event "the point is not covered by the rules chosen so far, the rule's literal is true, and the
label differs from the rule's output".
It appends the first rule whose answer is at most the tolerance `τ`.
When the rounds are over it asks for the probability that an uncovered point is labelled `false`
and `true`, and takes the default with the smaller answer.

## Main definitions
* `DecisionList.Rule`, `DecisionList.evalList`, `DecisionList.decisionListClass`: the rules, the
  decision list they form, and the class of all 1-decision lists over `n` features.
* `DecisionList.learner`: the statistical query learner of tolerance `τ`.

## Main results
* `DecisionList.learner_learns`: for every distribution on the `2 ^ n` points, `learner n τ` learns
  the class with tolerance `τ` and error `(4 n + 2) · τ`.
* `DecisionList.learner_isQueryBounded`: it makes at most `(2 n + 1) · 4 n + 2` queries.
* `DecisionList.decisionList_sqLearnable`: for every `ε > 0` there is a learner with tolerance
  `ε / (4 n + 2)` and `(2 n + 1) · 4 n + 2` queries that learns the class with error `ε` under
  every distribution; the learner does not depend on the distribution.
* `DecisionList.decisionList_sqDim_le`: the statistical query dimension of the class under any
  distribution is at most a polynomial in `n`.

## Why the number of rounds is `2 n + 1`
A round appends a rule whose literal is new, and there are `2 n` literals, so at most `2 n` rounds
append.
If no rule is accepted, then no unused rule has an answer at most `τ`, so no unused rule is pure
(makes no error) on the uncovered points of positive probability; the first rule of the target list
that fires on such a point is pure, so no uncovered point of positive probability fires any rule of
the target, and the target is constant on them.

The learner tolerates answers adversarially chosen within `τ` of the truth, even adaptively, since
`Learns` quantifies over all of them.
It reads no sample and makes no assumption on the distribution.
-/


@[expose] public section

namespace DecisionList

open Cslib Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery Finset

/-! ## The class of 1-decision lists -/

/-- A **rule** of a 1-decision list over `n` Boolean features: the feature index, the polarity of
the literal (the literal is the feature if `true`, its negation if `false`), and the output bit. -/
abbrev Rule (n : ℕ) := Fin n × Bool × Bool

/-- The rule **fires** on `x` when its literal is true on `x`. -/
def Rule.fires {n : ℕ} (ρ : Rule n) (x : Fin n → Bool) : Bool := x ρ.1 == ρ.2.1

/-- Some rule of the list fires on `x`. -/
def covered {n : ℕ} (L : List (Rule n)) (x : Fin n → Bool) : Bool := L.any fun ρ => ρ.fires x

/-- The decision list of the rules `L` with the default bit `d`: the output of the first rule that
fires, and `d` if none does. -/
def evalList {n : ℕ} : List (Rule n) → Bool → (Fin n → Bool) → Bool
  | [], d, _ => d
  | ρ :: L, d, x => if ρ.fires x then ρ.2.2 else evalList L d x

/-- The class of **1-decision lists** over `n` Boolean features [Rivest 1987]. -/
def decisionListClass (n : ℕ) : PACLearning.ConceptClass (Fin n → Bool) Bool :=
  {f | ∃ (L : List (Rule n)) (d : Bool), f = evalList L d}

section Lemmas

variable {n : ℕ}

private theorem covered_nil (x : Fin n → Bool) : covered ([] : List (Rule n)) x = false := rfl

private theorem covered_cons (ρ : Rule n) (L : List (Rule n)) (x : Fin n → Bool) :
    covered (ρ :: L) x = (ρ.fires x || covered L x) := by
  simp [covered]

private theorem covered_append_single (L : List (Rule n)) (ρ : Rule n) (x : Fin n → Bool) :
    covered (L ++ [ρ]) x = (covered L x || ρ.fires x) := by
  simp [covered]

private theorem evalList_of_not_covered {L : List (Rule n)} {x : Fin n → Bool}
    (h : covered L x = false)
    (d : Bool) : evalList L d x = d := by
  induction L with
  | nil => rfl
  | cons ρ L ih =>
    rw [covered_cons, Bool.or_eq_false_iff] at h
    simp [evalList, h.1, ih h.2]

private theorem evalList_append_single (L : List (Rule n)) (ρ : Rule n) (d : Bool)
    (x : Fin n → Bool) :
    evalList (L ++ [ρ]) d x =
      if covered L x then evalList L d x else if ρ.fires x then ρ.2.2 else d := by
  induction L with
  | nil => simp [evalList, covered]
  | cons σ L ih =>
    by_cases hσ : σ.fires x = true
    · simp [evalList, covered_cons, hσ]
    · have hσ' : σ.fires x = false := by simpa using hσ
      simp [evalList, covered_cons, hσ', ih]

/-- The first rule of a list that fires on some point of `S` is pure on `S`: wherever it fires on
`S`, the list outputs its output. -/
private theorem exists_pure_rule (T : List (Rule n)) (d : Bool) (S : (Fin n → Bool) → Prop)
    (h : ∃ x, S x ∧ covered T x = true) :
    ∃ r ∈ T, (∃ x, S x ∧ r.fires x = true) ∧
      ∀ x, S x → r.fires x = true → evalList T d x = r.2.2 := by
  induction T with
  | nil => obtain ⟨x, -, hx⟩ := h; simp [covered_nil] at hx
  | cons σ T ih =>
    by_cases hS : ∃ x, S x ∧ σ.fires x = true
    · exact ⟨σ, List.mem_cons_self, hS, fun x _ hf => by simp [evalList, hf]⟩
    · push Not at hS
      obtain ⟨x, hx, hcov⟩ := h
      have hσ : σ.fires x = false := by simpa using hS x hx
      have hcov' : covered T x = true := by simpa [covered_cons, hσ] using hcov
      obtain ⟨r, hr, hex, hpure⟩ := ih ⟨x, hx, hcov'⟩
      refine ⟨r, List.mem_cons_of_mem _ hr, hex, fun y hy hf => ?_⟩
      have hσy : σ.fires y = false := by simpa using hS y hy
      simp [evalList, hσy, hpure y hy hf]

end Lemmas

/-! ## The statistical queries -/

variable {n : ℕ}

/-- The query of the rule `ρ` after the rules `L`: `1` on an example that is not covered by `L`,
on which `ρ` fires, and whose label differs from the output of `ρ`. -/
def ruleQuery (L : List (Rule n)) (ρ : Rule n) : Query (Fin n → Bool) where
  toFun x y := if (!covered L x && ρ.fires x && (y != ρ.2.2)) = true then 1 else 0
  abs_le_one' x y := by split_ifs <;> simp

/-- The query of the default bit `b` after the rules `L`: `1` on an example that is not covered by
`L` and whose label differs from `b`. -/
def defaultQuery (L : List (Rule n)) (b : Bool) : Query (Fin n → Bool) where
  toFun x y := if (!covered L x && (y != b)) = true then 1 else 0
  abs_le_one' x y := by split_ifs <;> simp

/-- The rules not yet used: those whose literal is not the literal of a rule of `L`. -/
noncomputable def candidates (L : List (Rule n)) : List (Rule n) :=
  (Finset.univ : Finset (Rule n)).toList.filter fun ρ =>
    !(L.any fun σ => σ.1 == ρ.1 && σ.2.1 == ρ.2.1)

/-- Ask the query of the rule `ρ` after `L`, and return `ρ` with the answer. -/
noncomputable def askRule (L : List (Rule n)) (ρ : Rule n) :
    OracleComp (spec (Fin n → Bool)) (Rule n × ℝ) :=
  (ρ, ·) <$> OracleComp.query (spec := spec (Fin n → Bool)) (ruleQuery L ρ)

/-- **One round**: ask for the error of every unused rule, and append the first whose answer is at
most `τ`, if there is one. -/
noncomputable def round (τ : ℝ) (L : List (Rule n)) :
    OracleComp (spec (Fin n → Bool)) (List (Rule n)) := do
  let answers ← (candidates L).mapM (askRule L)
  pure (match answers.find? (fun p => decide (p.2 ≤ τ)) with
    | some p => L ++ [p.1]
    | none => L)

/-- `k` rounds from the rules `L`. -/
noncomputable def rounds (τ : ℝ) :
    ℕ → List (Rule n) → OracleComp (spec (Fin n → Bool)) (List (Rule n))
  | 0, L => pure L
  | k + 1, L => round τ L >>= rounds τ k

/-- **The learner** of tolerance `τ`: `2 n + 1` rounds, then the default bit whose answer is
smaller. -/
noncomputable def learner (n : ℕ) (τ : ℝ) :
    OracleComp (spec (Fin n → Bool)) ((Fin n → Bool) → Bool) := do
  let L ← rounds τ (2 * n + 1) []
  let a0 ← OracleComp.query (spec := spec (Fin n → Bool)) (defaultQuery L false)
  let a1 ← OracleComp.query (spec := spec (Fin n → Bool)) (defaultQuery L true)
  pure (evalList L (decide (a1 < a0)))


/-! ## The error of a decision list, accounted rule by rule -/

section Accounting

/-- The expectation of the query of the rule `ρ` after `L`: the probability of an uncovered point on
which `ρ` fires and the label differs from the output of `ρ`. -/
private theorem expect_ruleQuery (D : PMF (Fin n → Bool)) (c : (Fin n → Bool) → Bool)
    (L : List (Rule n))
    (ρ : Rule n) :
    expect D c (ruleQuery L ρ) =
      ∑ x, (D x).toReal * (if (!covered L x && ρ.fires x && (c x != ρ.2.2)) = true then 1 else 0) :=
  rfl

/-- The expectation of the query of the default bit `b` after `L`: the probability of an uncovered
point whose label differs from `b`. -/
private theorem expect_defaultQuery (D : PMF (Fin n → Bool)) (c : (Fin n → Bool) → Bool)
    (L : List (Rule n)) (b : Bool) :
    expect D c (defaultQuery L b) =
      ∑ x, (D x).toReal * (if (!covered L x && (c x != b)) = true then 1 else 0) :=
  rfl

private theorem pointwise_append (cov fr e cx d o : Bool) (h : cov = false → e = d) :
    (if cx = (if cov = true then e else if fr = true then o else d) then (0 : ℝ) else 1) =
      (if cx = e then 0 else 1) - (if (!cov && (cx != d)) = true then 1 else 0)
        + (if (!cov && fr && (cx != o)) = true then 1 else 0)
        + (if (!(cov || fr) && (cx != d)) = true then 1 else 0) := by
  cases cov <;> cases fr <;> cases e <;> cases cx <;> cases d <;> cases o <;> simp at h ⊢

/-- **The error of a longer list**: appending the rule `ρ` to `L` changes the error by the error of
`ρ` on the points it takes over, and moves the default's share from `L` to `L ++ [ρ]`. -/
private theorem disagreement_append_single (D : PMF (Fin n → Bool)) (c : (Fin n → Bool) → Bool)
    (L : List (Rule n)) (ρ : Rule n) (d : Bool) :
    disagreement D c (evalList (L ++ [ρ]) d) =
      disagreement D c (evalList L d) - expect D c (defaultQuery L d)
        + expect D c (ruleQuery L ρ) + expect D c (defaultQuery (L ++ [ρ]) d) := by
  simp only [disagreement, expect_ruleQuery, expect_defaultQuery, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [evalList_append_single, covered_append_single]
  rw [← mul_sub, ← mul_add, ← mul_add]
  congr 1
  exact pointwise_append _ _ _ _ _ _ fun h => evalList_of_not_covered h d

/-- With no rule, the error is the default's share. -/
private theorem disagreement_nil (D : PMF (Fin n → Bool)) (c : (Fin n → Bool) → Bool) (d : Bool) :
    disagreement D c (evalList ([] : List (Rule n)) d) =
      expect D c (defaultQuery ([] : List (Rule n)) d) := by
  rw [expect_defaultQuery, disagreement]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  cases hc : c x <;> cases d <;> simp [evalList, covered_nil]

end Accounting


/-! ## One round -/

section Round

variable {D : PMF (Fin n → Bool)} {c : (Fin n → Bool) → Bool} {τ : ℝ}

/-- The answers a round collects: each is a valid answer to the query of a candidate, and every
candidate is answered. -/
private theorem forall₂_askRule {L : List (Rule n)} {cs : List (Rule n)}
    {answers : List (Rule n × ℝ)}
    (h : List.Forall₂ (fun ρ p => p ∈ OracleComp.supportWith (valid D c τ) (askRule L ρ)) cs
      answers) :
    (∀ p ∈ answers, p.1 ∈ cs ∧ |p.2 - expect D c (ruleQuery L p.1)| ≤ τ) ∧
      ∀ ρ ∈ cs, ∃ a, (ρ, a) ∈ answers := by
  induction h with
  | nil => exact ⟨fun _ hp => absurd hp List.not_mem_nil, fun _ hρ => absurd hρ List.not_mem_nil⟩
  | @cons ρ p cs answers hp _ ih =>
    rw [askRule, OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_query] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    refine ⟨fun p' hp' => ?_, fun ρ' hρ' => ?_⟩
    · rcases List.mem_cons.1 hp' with rfl | hp'
      · exact ⟨List.mem_cons_self, ha⟩
      · obtain ⟨h1, h2⟩ := ih.1 p' hp'
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 hρ' with rfl | hρ'
      · exact ⟨a, List.mem_cons_self⟩
      · obtain ⟨a', ha'⟩ := ih.2 ρ' hρ'
        exact ⟨a', List.mem_cons_of_mem _ ha'⟩

/-- **What a round does.** Against any answers within the tolerance, a round either appends an
unused rule whose error is at most `2 τ`, or leaves the list unchanged because every unused rule has
a positive error. -/
private theorem mem_round {L L' : List (Rule n)}
    (h : L' ∈ OracleComp.supportWith (valid D c τ) (round τ L)) :
    (∃ ρ ∈ candidates L, L' = L ++ [ρ] ∧ expect D c (ruleQuery L ρ) ≤ 2 * τ) ∨
      (L' = L ∧ ∀ ρ ∈ candidates L, 0 < expect D c (ruleQuery L ρ)) := by
  rw [round, OracleComp.mem_supportWith_bind_iff] at h
  obtain ⟨answers, hans, hL'⟩ := h
  rw [OracleComp.mem_supportWith_mapM_iff] at hans
  obtain ⟨hvalid, hcovered⟩ := forall₂_askRule hans
  rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hL'
  cases hfind : answers.find? (fun p => decide (p.2 ≤ τ)) with
  | some p =>
    rw [hfind] at hL'
    have hmem := List.mem_of_find?_eq_some hfind
    have hle := List.find?_some hfind
    obtain ⟨hcand, hv⟩ := hvalid p hmem
    left
    refine ⟨p.1, hcand, hL', ?_⟩
    have hle' : p.2 ≤ τ := by simpa using hle
    have := (abs_le.1 hv).1
    linarith
  | none =>
    rw [hfind] at hL'
    right
    refine ⟨hL', fun ρ hρ => ?_⟩
    obtain ⟨a, ha⟩ := hcovered ρ hρ
    have hnone := List.find?_eq_none.1 hfind (ρ, a) ha
    have hgt : τ < a := by simpa using hnone
    have := (abs_le.1 (hvalid (ρ, a) ha).2).2
    linarith

end Round


/-! ## The invariants of the rounds -/

section Invariants

variable {D : PMF (Fin n → Bool)} {c : (Fin n → Bool) → Bool} {τ : ℝ} {T : List (Rule n)}
  {dT : Bool}

/-- The rules `L` are **stuck** against the target list `T` when no uncovered point of positive
probability is covered by `T`: on the uncovered mass the target is constant. -/
private def Stuck (D : PMF (Fin n → Bool)) (T L : List (Rule n)) : Prop :=
  ∀ x, D x ≠ 0 → covered L x = false → covered T x = false

private theorem covered_append_eq_false {L M : List (Rule n)} {x : Fin n → Bool}
    (h : covered (L ++ M) x = false) : covered L x = false := by
  simp only [covered, List.any_append, Bool.or_eq_false_iff] at h ⊢
  exact h.1

private theorem Stuck.of_prefix {L L' : List (Rule n)} (h : Stuck D T L) (hp : L <+: L') :
    Stuck D T L' := by
  obtain ⟨M, rfl⟩ := hp
  exact fun x hx hc => h x hx (covered_append_eq_false hc)

/-- When `L` is not stuck, some unused rule of the target is pure on the uncovered mass: it makes
no error. -/
private theorem exists_pure_candidate (hcT : c = evalList T dT) {L : List (Rule n)}
    (hns : ¬ Stuck D T L) : ∃ ρ ∈ candidates L, expect D c (ruleQuery L ρ) = 0 := by
  unfold Stuck at hns
  push Not at hns
  obtain ⟨x₁, hD₁, hc₁, hT₁⟩ := hns
  obtain ⟨r, hrT, ⟨x₀, ⟨hD₀, hcov₀⟩, hfire₀⟩, hpure⟩ :=
    exists_pure_rule T dT (fun x => D x ≠ 0 ∧ covered L x = false)
      ⟨x₁, ⟨hD₁, hc₁⟩, by simpa using hT₁⟩
  refine ⟨r, ?_, ?_⟩
  · unfold candidates
    rw [List.mem_filter]
    refine ⟨Finset.mem_toList.2 (Finset.mem_univ r), ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro σ hσ hσr
    simp only [Bool.and_eq_true, beq_iff_eq] at hσr
    have hfσ : σ.fires x₀ = true := by
      simp only [Rule.fires, beq_iff_eq] at hfire₀ ⊢
      rw [hσr.1, hσr.2]
      exact hfire₀
    have : covered L x₀ = true := by
      simp only [covered, List.any_eq_true]
      exact ⟨σ, hσ, hfσ⟩
    rw [hcov₀] at this
    exact absurd this (by simp)
  · rw [expect_ruleQuery]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : D x = 0
    · simp [hx]
    · by_cases hcv : covered L x = false
      · by_cases hf : r.fires x = true
        · have := hpure x ⟨hx, hcv⟩ hf
          rw [hcT]
          simp [this]
        · simp [hf]
      · simp at hcv
        simp [hcv]

/-- The invariant of a list built by the rounds: its literals are distinct and its error is at most
`2 τ` per rule plus the default's share. -/
private def Good (D : PMF (Fin n → Bool)) (c : (Fin n → Bool) → Bool) (τ : ℝ) (L : List (Rule n)) :
    Prop :=
  (L.map fun ρ => (ρ.1, ρ.2.1)).Nodup ∧
    ∀ d, disagreement D c (evalList L d) ≤ 2 * τ * L.length + expect D c (defaultQuery L d)

private theorem good_nil : Good D c τ ([] : List (Rule n)) :=
  ⟨List.nodup_nil, fun d => by simp [disagreement_nil]⟩

private theorem Good.append {L : List (Rule n)} {ρ : Rule n} (hg : Good D c τ L)
    (hρ : ρ ∈ candidates L)
    (he : expect D c (ruleQuery L ρ) ≤ 2 * τ) : Good D c τ (L ++ [ρ]) := by
  refine ⟨?_, fun d => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hg.1, List.nodup_singleton _, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    intro a ha b hb
    subst hb
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ha
    intro hσρ
    unfold candidates at hρ
    rw [List.mem_filter] at hρ
    have h2 := hρ.2
    simp only [Bool.not_eq_true', List.any_eq_false] at h2
    apply h2 σ hσ
    simp only [Prod.mk.injEq] at hσρ
    simp [hσρ.1, hσρ.2]
  · rw [disagreement_append_single]
    have := hg.2 d
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

/-- **The rounds.** Starting from a good list, any `k` rounds against answers within the tolerance
end in a good extension of it, which is either stuck against the target or has gained `k` rules. -/
private theorem rounds_inv (hcT : c = evalList T dT) :
    ∀ (k : ℕ) (L L' : List (Rule n)), Good D c τ L →
      L' ∈ OracleComp.supportWith (valid D c τ) (rounds τ k L) →
      Good D c τ L' ∧ L <+: L' ∧ (Stuck D T L' ∨ L'.length = L.length + k) := by
  intro k
  induction k with
  | zero =>
    intro L L' hg h
    rw [rounds, OracleComp.supportWith_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨hg, List.prefix_refl _, Or.inr rfl⟩
  | succ k ih =>
    intro L L' hg h
    rw [rounds, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨L₁, hL₁, h⟩ := h
    rcases mem_round hL₁ with ⟨ρ, hρ, rfl, he⟩ | ⟨rfl, hall⟩
    · obtain ⟨hg', hpre, hcase⟩ := ih _ L' (hg.append hρ he) h
      refine ⟨hg', (List.prefix_append L [ρ]).trans hpre, ?_⟩
      rcases hcase with hs | hlen
      · exact Or.inl hs
      · right
        rw [hlen, List.length_append, List.length_singleton]
        omega
    · obtain ⟨hg', hpre, hcase⟩ := ih _ L' hg h
      have hstuck : Stuck D T L₁ := by
        by_contra hns
        obtain ⟨ρ, hρ, hzero⟩ := exists_pure_candidate hcT hns
        have := hall ρ hρ
        linarith
      exact ⟨hg', hpre, Or.inl (hstuck.of_prefix hpre)⟩

end Invariants


/-! ## The learner learns -/

section Learning

variable {D : PMF (Fin n → Bool)} {c : (Fin n → Bool) → Bool} {τ : ℝ} {T : List (Rule n)}
  {dT : Bool}

/-- On a stuck list the target's default has no error on the uncovered mass. -/
private theorem expect_defaultQuery_eq_zero (hcT : c = evalList T dT) {L : List (Rule n)}
    (hs : Stuck D T L) : expect D c (defaultQuery L dT) = 0 := by
  rw [expect_defaultQuery]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : D x = 0
  · simp [hx]
  · by_cases hcv : covered L x = false
    · have hT := hs x hx hcv
      have := evalList_of_not_covered hT dT
      rw [hcT]
      simp [this]
    · simp at hcv
      simp [hcv]

/-- **The default bit.** Of the two default queries, the bit with the smaller answer has error at
most `2 τ` when the target's default has none. -/
private theorem default_error_le {e₀ e₁ a₀ a₁ : ℝ} {dT : Bool} (hτ : 0 ≤ τ)
    (h₀ : |a₀ - e₀| ≤ τ) (h₁ : |a₁ - e₁| ≤ τ) (hz : (dT = false → e₀ = 0) ∧ (dT = true → e₁ = 0))
    (b : Bool) (hb : b = decide (a₁ < a₀)) :
    (if b then e₁ else e₀) ≤ 2 * τ := by
  have h₀' := abs_le.1 h₀
  have h₁' := abs_le.1 h₁
  cases hd : dT
  · rw [hd] at hz
    have he₀ := hz.1 rfl
    by_cases hlt : a₁ < a₀
    · simp [hb, hlt]
      linarith
    · simp [hb, hlt, he₀]
      linarith
  · rw [hd] at hz
    have he₁ := hz.2 rfl
    by_cases hlt : a₁ < a₀
    · simp [hb, hlt, he₁]
      linarith
    · simp [hb, hlt]
      linarith

/-- **The learner learns the class of 1-decision lists** under every distribution, with tolerance
`τ` and error `(4 n + 2) · τ`: the greedy covering method run on statistical queries answered
adversarially within `τ`. -/
theorem learner_learns (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (D : PMF (Fin n → Bool)) :
    Learns (learner n τ) D (decisionListClass n) τ ((4 * n + 2) * τ) := by
  refine ⟨hτ, ?_⟩
  intro c hc h hh
  obtain ⟨T, dT, hcT⟩ := hc
  unfold learner at hh
  rw [OracleComp.mem_supportWith_bind_iff] at hh
  obtain ⟨L, hL, hh⟩ := hh
  rw [OracleComp.mem_supportWith_bind_iff] at hh
  obtain ⟨a₀, ha₀, hh⟩ := hh
  rw [OracleComp.mem_supportWith_bind_iff] at hh
  obtain ⟨a₁, ha₁, hh⟩ := hh
  rw [OracleComp.eq_of_mem_supportWith_pure hh]
  rw [OracleComp.supportWith_query] at ha₀ ha₁
  have hv₀ : |a₀ - expect D c (defaultQuery L false)| ≤ τ := ha₀
  have hv₁ : |a₁ - expect D c (defaultQuery L true)| ≤ τ := ha₁
  obtain ⟨hgood, -, hcase⟩ := rounds_inv hcT (2 * n + 1) [] L good_nil hL
  -- the list has distinct literals, so at most `2 n` rules
  have hlen : L.length ≤ 2 * n := by
    have h1 := hgood.1.length_le_card
    rw [List.length_map] at h1
    simpa [Fintype.card_prod, mul_comm] using h1
  have hstuck : Stuck D T L := by
    rcases hcase with hs | hl
    · exact hs
    · simp at hl
      omega
  have hz : (dT = false → expect D c (defaultQuery L false) = 0) ∧
      (dT = true → expect D c (defaultQuery L true) = 0) :=
    ⟨fun hd => by rw [← hd]; exact expect_defaultQuery_eq_zero hcT hstuck,
      fun hd => by rw [← hd]; exact expect_defaultQuery_eq_zero hcT hstuck⟩
  have hdef := default_error_le hτ hv₀ hv₁ hz (decide (a₁ < a₀)) rfl
  have hdef' : expect D c (defaultQuery L (decide (a₁ < a₀))) ≤ 2 * τ := by
    cases hb : decide (a₁ < a₀) <;> simpa [hb] using hdef
  have hbound := hgood.2 (decide (a₁ < a₀))
  have hlen' : (L.length : ℝ) ≤ 2 * n := by exact_mod_cast hlen
  calc disagreement D c (evalList L (decide (a₁ < a₀)))
      ≤ 2 * τ * L.length + expect D c (defaultQuery L (decide (a₁ < a₀))) := hbound
    _ ≤ 2 * τ * (2 * n) + 2 * τ := by
        have := mul_le_mul_of_nonneg_left hlen' (by linarith : 0 ≤ 2 * τ)
        linarith
    _ = (4 * n + 2) * τ := by ring

end Learning


/-! ## The number of queries -/

section QueryCount

private theorem candidates_length_le (L : List (Rule n)) : (candidates L).length ≤ 4 * n := by
  unfold candidates
  refine (List.length_filter_le _ _).trans ?_
  rw [Finset.length_toList, Finset.card_univ]
  simp [Fintype.card_prod]
  omega

/-- A round makes one query for each unused rule, at most `4 n` in all. -/
private theorem isQueryBounded_round (τ : ℝ) (L : List (Rule n)) : (round τ L).IsQueryBounded
    (4 * n) := by
  have h := (OracleComp.IsCostBounded.mapM (cost := fun _ => 1) (n := 1) (inputs := candidates L)
    (program := askRule L) fun ρ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)).bind fun answers =>
    .pure
      (match answers.find? (fun p => decide (p.2 ≤ τ)) with
        | some p => L ++ [p.1]
        | none => L) 0
  rw [mul_one, add_zero] at h
  exact h.mono (candidates_length_le L)

private theorem isQueryBounded_rounds (τ : ℝ) :
    ∀ (k : ℕ) (L : List (Rule n)), (rounds τ k L).IsQueryBounded (k * (4 * n)) := by
  intro k
  induction k with
  | zero => intro L; exact .pure L _
  | succ k ih =>
    intro L
    have h := (isQueryBounded_round τ L).bind fun L₁ => ih L₁
    rw [rounds]
    exact h.mono (by rw [Nat.add_mul, one_mul]; omega)

/-- The learner makes at most `(2 n + 1) · 4 n + 2` queries on every path. -/
theorem learner_isQueryBounded (n : ℕ) (τ : ℝ) :
    (learner n τ).IsQueryBounded ((2 * n + 1) * (4 * n) + 2) := by
  have h := (isQueryBounded_rounds (n := n) τ (2 * n + 1) []).bind fun L =>
    ((OracleComp.IsCostBounded.query (spec := spec (Fin n → Bool)) (cost := fun _ => 1)
        (defaultQuery L false)).bind fun a₀ =>
      ((OracleComp.IsCostBounded.query (spec := spec (Fin n → Bool)) (cost := fun _ => 1)
          (defaultQuery L true)).bind fun a₁ =>
        .pure (evalList L (decide (a₁ < a₀))) 0))
  exact h.mono (by omega)

end QueryCount

/-- **One-decision lists are learnable from statistical queries.** For every `ε > 0`, the learner
of tolerance `ε / (4 n + 2)`, which makes at most `(2 n + 1) · 4 n + 2` queries, learns the class of
1-decision lists over `n` Boolean features with error `ε` under every distribution on the points:
the tolerance is inverse-polynomial in `n` and `1/ε` and the number of queries is polynomial in
`n`, as Kearns's definition asks, and the learner does not depend on the distribution. -/
theorem decisionList_sqLearnable (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Algorithm (Fin n → Bool)) (τ : ℝ) (q : ℕ), 0 < τ ∧ τ = ε / (4 * n + 2) ∧
      A.IsQueryBounded q ∧ q = (2 * n + 1) * (4 * n) + 2 ∧
      ∀ D : PMF (Fin n → Bool), Learns A D (decisionListClass n) τ ε := by
  have hpos : (0 : ℝ) < 4 * n + 2 := by positivity
  refine ⟨learner n (ε / (4 * n + 2)), ε / (4 * n + 2), (2 * n + 1) * (4 * n) + 2, by positivity,
    rfl, learner_isQueryBounded n _, rfl, fun D => ?_⟩
  have h := learner_learns n (div_nonneg hε.le hpos.le) D
  have e : (4 * (n : ℝ) + 2) * (ε / (4 * n + 2)) = ε := by field_simp
  rwa [e] at h

/-- **The statistical query dimension of the 1-decision lists is polynomial in `n`**, under every
distribution on the points: `sqDim D (decisionListClass n) ≤ (2 q + 2) (8 n + 5) ^ 2` with
`q = (2 n + 1) · 4 n + 2`.
This is the dimension lower bound of Blum et al. (1994), in the form
`LearnsStateless.sqDim_mul_sq_le`, applied to the learner at tolerance `1 / (8 n + 5)`, whose error
`(4 n + 2) / (8 n + 5)` leaves a correlation of at least the tolerance. -/
theorem decisionList_sqDim_le (n : ℕ) (D : PMF (Fin n → Bool)) :
    (sqDim D (decisionListClass n) : ℝ) ≤
      (2 * (((2 * n + 1) * (4 * n) + 2 : ℕ) : ℝ) + 2) * (8 * n + 5) ^ 2 := by
  have hpos : (0 : ℝ) < 8 * n + 5 := by positivity
  have hτ : (0 : ℝ) ≤ 1 / (8 * n + 5) := by positivity
  have hl := learner_learns n hτ D
  have h := (hl.learnsStateless).sqDim_mul_sq_le (learner_isQueryBounded n (1 / (8 * n + 5)))
    (by positivity) (by
      have : (1 : ℝ) / (8 * n + 5) = 1 - 2 * ((4 * n + 2) * (1 / (8 * n + 5))) := by
        field_simp
        ring
      exact this.le)
  have hτ2 : (0 : ℝ) < (1 / (8 * n + 5)) ^ 2 := by positivity
  rw [← le_div_iff₀ hτ2] at h
  calc (sqDim D (decisionListClass n) : ℝ)
      ≤ (2 * (((2 * n + 1) * (4 * n) + 2 : ℕ) : ℝ) + 2) / (1 / (8 * n + 5)) ^ 2 := h
    _ = (2 * (((2 * n + 1) * (4 * n) + 2 : ℕ) : ℝ) + 2) * (8 * n + 5) ^ 2 := by
        field_simp

set_option linter.style.longLine false in
/-- info: 'DecisionList.decisionList_sqDim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decisionList_sqDim_le

set_option linter.style.longLine false in
/-- info: 'DecisionList.learner_learns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms learner_learns

set_option linter.style.longLine false in
/-- info: 'DecisionList.learner_isQueryBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms learner_isQueryBounded

set_option linter.style.longLine false in
/-- info: 'DecisionList.decisionList_sqLearnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decisionList_sqLearnable

end DecisionList
