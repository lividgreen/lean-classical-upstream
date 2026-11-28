module

public import CodeLayer.AdditiveComplexity
public import CodeLayer.Code.EvalLaws

/-!
# Conditional additive complexity `KEcond`

Extends `CodeLayer/AdditiveComplexity.lean` (`E`, `elen`, `KE`) with the **conditional**
additive program-length measure: `KEcond x y` is the least `elen` of a program that maps the input
`y` to the output `x`. `KE x` is the case `y = 0` (`KEcond_zero`), the input-`0` convention of
`Computes`.

## What this establishes
* `KEcond`, `exists_min_Econd`, `KEcond_le_elen`: the definition, attained by some program, and the
  upper bound by any program computing `x` from `y`.
* `KEcond_zero`: the unconditional measure is the conditional one at input `0`.
* `KEcond_le`: conditioning never costs more than the unconditional price plus an absolute constant
  (`KEcond x y ≤ KE x + 6`): the program that ignores its input, `comp c zero`, computes `x` from
  every `y`.
* `finite_KEcond_le`, `card_KEcond_le`: the **conditional counting bound**, the analogue of
  `card_KE_le` — for every fixed condition `y`, at most `2 ^ (b + 1)` naturals `x` have
  `KEcond x y ≤ b`, because distinct outputs need distinct shortest programs at the fixed input and
  `E` is injective.
* `finite_elen_le`, `card_elen_le`: at most `2 ^ (b + 1)` programs have `elen c ≤ b`, the count of
  the programs themselves.
-/

@[expose] public section

namespace AdditiveComplexity

open Nat.Partrec Nat.Partrec.Code KolmogorovComplexity CodeEvalLaws

/-- **Conditional additive complexity**: the least additive length of a program that maps the input
`y` to the output `x`. -/
noncomputable def KEcond (x y : ℕ) : ℕ :=
  sInf {l | ∃ c : Code, eval c y = Part.some x ∧ elen c = l}

/-- `KEcond x y` is attained by some program (the minimand is nonempty, since the constant code
`Code.const x` maps every input to `x`). -/
theorem exists_min_Econd (x y : ℕ) :
    ∃ c : Code, eval c y = Part.some x ∧ elen c = KEcond x y := by
  have hne : {l | ∃ c : Code, eval c y = Part.some x ∧ elen c = l}.Nonempty :=
    ⟨elen (Code.const x), Code.const x, eval_const x y, rfl⟩
  obtain ⟨c, hc, hl⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, hl⟩

/-- Any program mapping `y` to `x` bounds `KEcond x y` by its own additive length. -/
theorem KEcond_le_elen {c : Code} {x y : ℕ} (h : eval c y = Part.some x) :
    KEcond x y ≤ elen c :=
  Nat.sInf_le ⟨c, h, rfl⟩

/-- The unconditional additive complexity is the conditional one at the input `0`. -/
theorem KEcond_zero (x : ℕ) : KEcond x 0 = KE x := rfl

/-- **Conditioning costs at most an absolute constant over the unconditional price**: the program
`comp c zero`, built from a shortest program `c` for `x` from the input `0`, ignores its input and
computes `x` from every `y`; its length is `elen c + 6`. -/
theorem KEcond_le (x y : ℕ) : KEcond x y ≤ KE x + 6 := by
  obtain ⟨c, hc, hl⟩ := exists_min_E x
  have hz : eval (Code.zero : Code) y = Part.some 0 := rfl
  have hcomp : eval (comp c Code.zero) y = Part.some x := (eval_comp_some hz).trans hc
  have hle := KEcond_le_elen hcomp
  rw [E_len_comp] at hle
  have hzlen : elen (Code.zero : Code) = 3 := rfl
  omega

/-- A shortest program for `x` at the input `y`. -/
private noncomputable def minCodeCond (y x : ℕ) : Code := (exists_min_Econd x y).choose

private theorem minCodeCond_eval (y x : ℕ) : eval (minCodeCond y x) y = Part.some x :=
  (exists_min_Econd x y).choose_spec.1

private theorem elen_minCodeCond (y x : ℕ) : elen (minCodeCond y x) = KEcond x y :=
  (exists_min_Econd x y).choose_spec.2

/-- Distinct outputs have distinct shortest programs at a fixed input: a program has one value at
the input, and `E` is injective. -/
private theorem minCodeCond_E_injective (y : ℕ) :
    Function.Injective fun x => E (minCodeCond y x) := by
  intro x x' h
  have hc : minCodeCond y x = minCodeCond y x' := E_injective h
  have hx := minCodeCond_eval y x
  have hx' := minCodeCond_eval y x'
  rw [hc] at hx
  exact Part.some_injective (hx.symm.trans hx')

/-- Only finitely many naturals are describable from a fixed condition within a fixed budget. -/
theorem finite_KEcond_le (y b : ℕ) : {x : ℕ | KEcond x y ≤ b}.Finite := by
  have hsub : {x : ℕ | KEcond x y ≤ b} ⊆ (fun x => E (minCodeCond y x)) ⁻¹' ↑(bitLists b) :=
    fun x hx => mem_bitLists (by
      change (E (minCodeCond y x)).length ≤ b
      rw [← elen]
      rw [elen_minCodeCond]; exact hx)
  exact Set.Finite.subset (Set.Finite.preimage (minCodeCond_E_injective y).injOn
    (bitLists b).finite_toSet) hsub

/-- **The conditional counting bound** (`card_KE_le`'s analogue): for every condition `y`, at most
`2 ^ (b + 1)` naturals have conditional complexity at most `b` given `y`. A budget of `b` bits
describes at most `2 ^ (b + 1)` objects from any fixed starting point. -/
theorem card_KEcond_le (y b : ℕ) : {x : ℕ | KEcond x y ≤ b}.ncard ≤ 2 ^ (b + 1) := by
  have hmaps : ∀ x ∈ {x : ℕ | KEcond x y ≤ b},
      (fun x => E (minCodeCond y x)) x ∈ (↑(bitLists b) : Set _) :=
    fun x hx => mem_bitLists (by
      change (E (minCodeCond y x)).length ≤ b
      rw [← elen]
      rw [elen_minCodeCond]; exact hx)
  have hle := Set.ncard_le_ncard_of_injOn (fun x => E (minCodeCond y x)) hmaps
    (minCodeCond_E_injective y).injOn (bitLists b).finite_toSet
  rw [Set.ncard_coe_finset] at hle
  have := card_bitLists b
  have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  omega

/-- Only finitely many programs have additive length at most `b`. -/
theorem finite_elen_le (b : ℕ) : {c : Code | elen c ≤ b}.Finite := by
  have hsub : {c : Code | elen c ≤ b} ⊆ E ⁻¹' ↑(bitLists b) := fun c hc => mem_bitLists hc
  exact Set.Finite.subset (Set.Finite.preimage E_injective.injOn (bitLists b).finite_toSet) hsub

/-- **The count of programs**: at most `2 ^ (b + 1)` programs have additive length at most `b`
(the bit-strings of length at most `b`, into which `E` injects). -/
theorem card_elen_le (b : ℕ) : {c : Code | elen c ≤ b}.ncard ≤ 2 ^ (b + 1) := by
  have hmaps : ∀ c ∈ {c : Code | elen c ≤ b}, E c ∈ (↑(bitLists b) : Set _) :=
    fun c hc => mem_bitLists hc
  have hle := Set.ncard_le_ncard_of_injOn E hmaps E_injective.injOn (bitLists b).finite_toSet
  rw [Set.ncard_coe_finset] at hle
  have := card_bitLists b
  have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  omega

end AdditiveComplexity
