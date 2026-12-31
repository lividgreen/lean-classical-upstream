module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Tactic.Ring

/-!
# Linearly recurrent words

A word `s : ℕ → α` is **linearly recurrent** with constant `L` when every factor of length `n`
starts within any `L * n` consecutive places. The facts below are those of Durand, F., Host, B. and
Skau, C. (1999), Substitutional dynamical systems, Bratteli diagrams and dimension groups,
*Ergodic Theory Dynam. Systems* 19, 953–993, §7.1, Theorem 24, with constants that suit a
one-sided word and elementary proofs; the constants differ from those of the source.

A definition of linear recurrence in another form, over factors given as lists, with the
statement on the distance of two occurrences over the two-letter alphabet, is formalized in the
Wolfram Institute's Rule 30 prize kit (`Rule30Equivalents.LinearRecurrence`).

## Main results

* `LinearlyRecurrent` — the definition.
* `linearlyRecurrent_of_periodic` — a word of period `g` is linearly recurrent with constant `g`.
* `LinearlyRecurrent.periodic_of_eventually` — an eventual period of a linearly recurrent word is a
  period.
* `LinearlyRecurrent.ncard_factors_le` — at most `L * n` factors of length `n`.
* `LinearlyRecurrent.lt_of_period_stretch` — in a linearly recurrent word with no period, a stretch
  of period `g` is shorter than `L * (g + 1)`.
-/

@[expose] public section

/-- A word is linearly recurrent with constant `L` when every factor of length `n` starts within
any `L * n` consecutive places. -/
def LinearlyRecurrent {α : Type*} (L : ℕ) (s : ℕ → α) : Prop :=
  ∀ n, 0 < n → ∀ i j, ∃ k, i ≤ k ∧ k < i + L * n ∧ ∀ m < n, s (k + m) = s (j + m)

/-- A word of period `g` is linearly recurrent with constant `g`. -/
theorem linearlyRecurrent_of_periodic {α : Type*} {s : ℕ → α} {g : ℕ} (hg : 0 < g)
    (h : ∀ i, s (i + g) = s i) : LinearlyRecurrent g s := by
  intro n hn i j
  have hper : Function.Periodic s g := h
  refine ⟨i + (j + (g - i % g)) % g, by omega, ?_, fun m _ => ?_⟩
  · have h1 : (j + (g - i % g)) % g < g := Nat.mod_lt _ hg
    have h2 : g ≤ g * n := Nat.le_mul_of_pos_right g hn
    omega
  · have key : (i + (j + (g - i % g)) % g + m) % g = (j + m) % g := by
      have hi : i % g < g := Nat.mod_lt _ hg
      have hdiv := Nat.mod_add_div i g
      have e1 : i + (j + (g - i % g)) + m = (j + m) + g * (i / g + 1) := by
        rw [Nat.mul_add, mul_one]
        omega
      have e2 : (i + (j + (g - i % g)) % g + m) % g = (i + (j + (g - i % g)) + m) % g :=
        Nat.ModEq.add_right m (Nat.ModEq.add_left i (Nat.mod_modEq _ g))
      rw [e2, e1, Nat.add_mul_mod_self_left]
    rw [← hper.map_mod_nat (i + (j + (g - i % g)) % g + m), key, hper.map_mod_nat]

namespace LinearlyRecurrent

variable {α : Type*} {L : ℕ} {s : ℕ → α}

/-- An eventual period of a linearly recurrent word is a period. -/
theorem periodic_of_eventually (hs : LinearlyRecurrent L s) {g N : ℕ} (hg : 0 < g)
    (h : ∀ i, N ≤ i → s (i + g) = s i) : ∀ i, s (i + g) = s i := by
  intro i
  obtain ⟨k, hk, -, heq⟩ := hs (g + 1) (Nat.succ_pos g) N i
  have h0 := heq 0 (by omega)
  have hg' := heq g (by omega)
  rw [add_zero, add_zero] at h0
  rw [← hg', ← h0]
  exact h k hk

/-- A linearly recurrent word with constant `L` has at most `L * n` factors of length `n`. -/
theorem ncard_factors_le (hs : LinearlyRecurrent L s) {n : ℕ} (hn : 0 < n) :
    {w : Fin n → α | ∃ i, ∀ m : Fin n, w m = s (i + m)}.ncard ≤ L * n ∧
      {w : Fin n → α | ∃ i, ∀ m : Fin n, w m = s (i + m)}.Finite := by
  have hsub : {w : Fin n → α | ∃ i, ∀ m : Fin n, w m = s (i + m)} ⊆
      (fun (k : ℕ) (m : Fin n) => s (k + m)) '' Set.Iio (L * n) := by
    rintro w ⟨j, hj⟩
    obtain ⟨k, -, hk, heq⟩ := hs n hn 0 j
    refine ⟨k, by simpa using hk, funext fun m => ?_⟩
    rw [hj m]
    exact heq m m.isLt
  have hfin : ((fun (k : ℕ) (m : Fin n) => s (k + m)) '' Set.Iio (L * n)).Finite :=
    (Set.finite_Iio _).image _
  refine ⟨?_, hfin.subset hsub⟩
  refine (Set.ncard_le_ncard hsub hfin).trans ?_
  refine (Set.ncard_image_le (Set.finite_Iio _)).trans ?_
  exact (Set.ncard_Iio_nat _).le

/-- In a linearly recurrent word with constant `L` and no period, a stretch of `N` places on which
`g` acts as a period is shorter than `L * (g + 1)`. -/
theorem lt_of_period_stretch (hs : LinearlyRecurrent L s)
    (hp : ¬ ∃ g, 0 < g ∧ ∀ i, s (i + g) = s i) {g i N : ℕ}
    (hg : 0 < g) (h : ∀ k, i ≤ k → k < i + N → s (k + g) = s k) : N < L * (g + 1) := by
  by_contra hcon
  refine hp ⟨g, hg, fun j => ?_⟩
  obtain ⟨k, hk, hk', heq⟩ := hs (g + 1) (Nat.succ_pos g) i j
  have h0 := heq 0 (by omega)
  have hg' := heq g (by omega)
  rw [add_zero, add_zero] at h0
  rw [← hg', ← h0]
  exact h k hk (by omega)

end LinearlyRecurrent
