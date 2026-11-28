module

public import Mathlib.Computability.PartrecCode

/-!
# Structural evaluation laws for `Nat.Partrec.Code`

Upstream states `Nat.Partrec.Code.eval` at the recursion constructor (`eval_prec_zero`,
`eval_prec_succ`) and at the derived codes (`eval_const`, `eval_id`, `eval_curry`), but not at
`zero`, `succ`, `comp`, `left`, `right` or `pair`, whose clauses are left to unfold definitionally
at each use. This module states those six, once.

* `eval_zero`, `eval_succ` — the two base codes output `0` and the successor of the input.
* `eval_comp` — composition in `bind` form: `comp a b` runs `b` and then `a` on its output.
* `eval_comp_some` — composition in the common case where the inner code converges: once `b`
  outputs `v` on `j`, running `comp a b` on `j` is running `a` on `v`.
* `eval_left'`, `eval_right'` — the two projections are the halves of `Nat.unpair`.
* `eval_pair_bind` — pairing in `bind`/`map` form. Upstream's clause is written with `<*>`, which
  does not meet a `bind`-shaped goal.
* `eval_rfind'_unfold` — unbounded search as a one-probe recurrence: upstream states the `rfind'`
  clause through `Nat.rfind` over an offset, and this turns it into probing once and, if the probe
  is non-zero, searching again from the next offset.

It also holds the output-from-nothing convention shared by the complexity measures built on codes:
`KolmogorovComplexity.Computes` (a code computes `x` when it outputs `x` on input `0`),
`KolmogorovComplexity.const_computes` and `KolmogorovComplexity.Computes.unique` (a code computes
at most one value).

The module stays deliberately light: it knows codes and their evaluation, and nothing about the
step-counting cost model built on top of them.
-/

-- "deliberately light: … nothing about the step-counting cost model"

@[expose] public section

assert_not_exists TimeCost.tc

namespace CodeEvalLaws

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Base eval law: `zero` outputs `0` on every input. -/
theorem eval_zero (n : ℕ) : eval zero n = Part.some 0 := rfl

/-- Base eval law: `succ` outputs the successor of its input. -/
theorem eval_succ (n : ℕ) : eval succ n = Part.some (n + 1) := rfl

/-- `eval`'s `comp` clause in `bind` form: `comp a b` runs `b` on `j` and then `a` on whatever `b`
outputs. -/
theorem eval_comp (a b : Code) (j : ℕ) : eval (comp a b) j = (eval b j).bind (eval a) := rfl

/-- If `b` outputs `v` on input `j`, then `comp a b` runs `a` on `v` (the `comp` eval law is
definitional, then `Part.bind_some`). -/
theorem eval_comp_some {a b : Code} {j v : ℕ} (hv : eval b j = Part.some v) :
    eval (comp a b) j = eval a v := by
  change eval b j >>= eval a = eval a v
  rw [hv]
  exact Part.bind_some v (eval a)

/-- Base eval law: `left` is left unpairing. -/
theorem eval_left' (x : ℕ) : eval left x = Part.some x.unpair.1 := rfl

/-- Base eval law: `right` is right unpairing. -/
theorem eval_right' (x : ℕ) : eval right x = Part.some x.unpair.2 := rfl

/-- `eval`'s `pair` clause in bind/map form (upstream states it with `<*>`). -/
theorem eval_pair_bind (cf cg : Code) (n : ℕ) :
    eval (pair cf cg) n = (eval cf n).bind fun u => (eval cg n).map (Nat.pair u) := by
  ext x
  simp [eval, Seq.seq]


/-! ## Unbounded search, as a one-probe recurrence -/

/-- A search probe reports `true` exactly when the probed code returns `0`. -/
private theorem probe_true {o : Part ℕ} : (true ∈ (fun x => decide (x = 0)) <$> o) ↔ 0 ∈ o := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    have : z = 0 := by simpa using hz0
    exact this ▸ hz
  · intro h
    exact ⟨0, h, by simp⟩

/-- A search probe reports `false` exactly when the probed code returns something non-zero. -/
private theorem probe_false {o : Part ℕ} :
    (false ∈ (fun x => decide (x = 0)) <$> o) ↔ ∃ z ∈ o, z ≠ 0 := by
  rw [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩
  · rintro ⟨z, hz, hz0⟩
    exact ⟨z, hz, by simpa using hz0⟩

/-- **The `rfind'` recurrence.** Mathlib defines `eval (rfind' cf)` through `Nat.rfind` over an
offset; this form probes once and either answers or moves the offset up by one. The two agree:
searching from `m` is probing at `m` and, if the probe is non-zero, searching from `m + 1`. -/
theorem eval_rfind'_unfold (cf : Code) (a m : ℕ) :
    eval (Code.rfind' cf) (Nat.pair a m) =
      (eval cf (Nat.pair a m)).bind fun v =>
        if v = 0 then Part.some m else eval (Code.rfind' cf) (Nat.pair a (m + 1)) := by
  have hev : ∀ b : ℕ, eval (Code.rfind' cf) (Nat.pair a b) =
      (Nat.rfind fun n =>
        (fun x => decide (x = 0)) <$> eval cf (Nat.pair a (n + b))).map (· + b) := by
    intro b
    simp only [eval, Nat.unpaired, Nat.unpair_pair]
  apply Part.ext
  intro x
  rw [hev m, Part.mem_map_iff, Part.mem_bind_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨hspec, hmin⟩ := Nat.mem_rfind.mp hn
    rw [probe_true] at hspec
    cases n with
    | zero => exact ⟨0, by simpa using hspec, by simp⟩
    | succ n' =>
        obtain ⟨w, hw, hwne⟩ := probe_false.1 (hmin (Nat.succ_pos n'))
        refine ⟨w, by simpa using hw, ?_⟩
        rw [ite_eq_right hwne, hev (m + 1), Part.mem_map_iff]
        refine ⟨n', ?_, by omega⟩
        apply Nat.mem_rfind.mpr
        refine ⟨probe_true.2 ?_, ?_⟩
        · rw [show n' + (m + 1) = n' + 1 + m from by omega]
          exact hspec
        · intro i hi
          refine probe_false.2 ?_
          obtain ⟨z, hz, hzne⟩ := probe_false.1 (hmin (by omega : i + 1 < n' + 1))
          exact ⟨z, by rw [show i + (m + 1) = i + 1 + m from by omega]; exact hz, hzne⟩
  · rintro ⟨v, hv, hx⟩
    by_cases hv0 : v = 0
    · subst hv0
      rw [ite_eq_left rfl, Part.mem_some_iff] at hx
      subst hx
      refine ⟨0, ?_, by omega⟩
      apply Nat.mem_rfind.mpr
      refine ⟨probe_true.2 (by simpa using hv), ?_⟩
      intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · rw [ite_eq_right hv0, hev (m + 1), Part.mem_map_iff] at hx
      obtain ⟨n', hn', rfl⟩ := hx
      obtain ⟨hspec, hmin⟩ := Nat.mem_rfind.mp hn'
      refine ⟨n' + 1, ?_, by omega⟩
      apply Nat.mem_rfind.mpr
      refine ⟨probe_true.2 ?_, ?_⟩
      · rw [show n' + 1 + m = n' + (m + 1) from by omega]
        exact probe_true.1 hspec
      · intro i hi
        refine probe_false.2 ?_
        cases i with
        | zero => exact ⟨v, by simpa using hv, hv0⟩
        | succ i' =>
            obtain ⟨z, hz, hzne⟩ := probe_false.1 (hmin (by omega : i' < n'))
            exact ⟨z, by rw [show i' + 1 + m = i' + (m + 1) from by omega]; exact hz, hzne⟩

end CodeEvalLaws

namespace KolmogorovComplexity

open Nat.Partrec Nat.Partrec.Code

/-- `c` computes `x`, output-from-nothing convention: run on input `0`. -/
def Computes (c : Code) (x : ℕ) : Prop := c.eval 0 = Part.some x

/-- A code computes at most one value: its output on input `0` is a single `Part.some`. -/
theorem Computes.unique {c : Code} {x y : ℕ} (hx : Computes c x) (hy : Computes c y) : x = y := by
  unfold Computes at hx hy
  exact Part.some_injective (hx.symm.trans hy)

/-- The constant code outputs `x` from any input. -/
theorem const_computes (x : ℕ) : Computes (Code.const x) x := by
  simp [Computes, eval_const]

end KolmogorovComplexity
