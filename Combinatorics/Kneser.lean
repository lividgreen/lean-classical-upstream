module

public import Combinatorics.Kneser.Kneser

/-!
# Kneser's addition theorem for the `j`-fold sumset of one set

Kneser's theorem (M. Kneser, "Abschätzung der asymptotischen Dichte von Summenmengen",
Math. Z. 58 (1953) 459–484) bounds a sumset `s + t` below by `|s + H| + |t + H| - |H|`, where `H`
is the stabilizer of `s + t`.
Its proof is not repeated here: the two-set form `Finset.add_kneser` is the Lean proof of
M. Bakšys and Y. Dillies (library `MiscYD`), ported into `Combinatorics.Kneser.Kneser`, which
proves it for a finite subset of an additive commutative group without any further hypothesis.

This module derives the form for several summands of one set, as in T. Tao and V. Vu, *Additive
Combinatorics* (2006), §5.2: with `S := j • s` the `j`-fold sumset and `H` its stabilizer,
`|S| ≥ j · |s + H| - (j - 1) · |H|`, written without subtraction.
The derivation is by induction on `j`: replacing `s` by the `H`-periodic set `s + H` changes neither
`S` nor `H`, and the stabilizer of the `(j - 1)`-fold sumset is contained in `H` (the stabilizer of
a sumset contains that of either summand).

## Main results

* `Finset.kneser_nsmul` — `j * |s + H| ≤ |j • s| + (j - 1) * |H|` for `H` the stabilizer of the
  `j`-fold sumset `j • s` of a nonempty finite set `s`.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

/-- Every positive multiple of the stabilizer of a finite set is that stabilizer. -/
private theorem succ_nsmul_addStab (s : Finset α) (k : ℕ) : (k + 1) • s.addStab = s.addStab := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, addStab_add_addStab]

/-- The case of the `(j + 1)`-fold sumset of `Finset.kneser_nsmul`, proved by induction on `j`. -/
private theorem kneser_nsmul_succ {s : Finset α} (hs : s.Nonempty) (j : ℕ) :
    (j + 1) * #(s + ((j + 1) • s).addStab)
      ≤ #((j + 1) • s) + j * #(((j + 1) • s).addStab) := by
  induction j generalizing s with
  | zero => simp [add_addStab]
  | succ j ih =>
    set S : Finset α := (j + 1 + 1) • s with hS
    set H : Finset α := S.addStab with hH
    have hSne : S.Nonempty := hs.nsmul
    have hH0 : (0 : α) ∈ H := zero_mem_addStab.mpr hSne
    -- the `H`-periodic replacement `s + H` of `s` has the same `(j + 2)`-fold sumset
    set s' : Finset α := s + H with hs'
    have hs'ne : s'.Nonempty := hs.add ⟨0, hH0⟩
    have hSs' : (j + 1 + 1) • s' = S := by
      rw [hs', nsmul_add, succ_nsmul_addStab, hS, add_addStab]
    have hs'H : s' + H = s' := by
      rw [hs', add_assoc, addStab_add_addStab]
    set A : Finset α := (j + 1) • s' with hA
    have hAs' : A + s' = S := by rw [← hSs', succ_nsmul]
    have hAne : A.Nonempty := hs'ne.nsmul
    -- Kneser's theorem for `A` and `s'`, whose sum is `S` with stabilizer `H`
    have hK : #(A + H) + #(s' + H) ≤ #S + #H := by
      have h := add_kneser A s'
      rwa [hAs'] at h
    have hAH : #A ≤ #(A + H) := card_le_card (subset_add_left A hH0)
    have hKH : A.addStab ⊆ H := by
      have h := subset_addStab_add_left (s := A) hs'ne
      rwa [hAs'] at h
    have hIH := ih hs'ne
    have hs'K : #s' ≤ #(s' + A.addStab) :=
      card_le_card (subset_add_left s' (zero_mem_addStab.mpr hAne))
    have hKc : #A.addStab ≤ #H := card_le_card hKH
    have h1 : (j + 1) * #s' ≤ (j + 1) * #(s' + A.addStab) := Nat.mul_le_mul_left _ hs'K
    have h2 : j * #A.addStab ≤ j * #H := Nat.mul_le_mul_left _ hKc
    rw [hs'H] at hK
    nlinarith [hIH, h1, h2, hK, hAH]

/-- **Kneser's addition theorem for the `j`-fold sumset of one set** (M. Kneser, Math. Z. 58 (1953)
459–484; for several summands, T. Tao and V. Vu, *Additive Combinatorics*, §5.2): for a nonempty
finite set `s` of an additive commutative group, `j` positive and `H` the stabilizer of the
`j`-fold sumset `j • s`, `j * |s + H| ≤ |j • s| + (j - 1) * |H|`.
It follows by induction on `j` from the two-set form `Finset.add_kneser`. -/
theorem kneser_nsmul {s : Finset α} {j : ℕ} (hs : s.Nonempty) (hj : 0 < j) :
    j * #(s + (j • s).addStab) ≤ #(j • s) + (j - 1) * #((j • s).addStab) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simpa using kneser_nsmul_succ hs i

/-- **A witness for `Finset.kneser_nsmul`**: in `ℤ / 6` the set `{0, 3}` has the doubled set
`{0, 3}` with a non-trivial stabilizer of two elements, and the bound holds with equality there. -/
theorem kneser_nsmul_nonvacuous :
    ∃ (s : Finset (ZMod 6)) (j : ℕ), s.Nonempty ∧ 0 < j ∧ 1 < #((j • s).addStab) ∧
      j * #(s + (j • s).addStab) = #(j • s) + (j - 1) * #((j • s).addStab) := by
  have h : (2 : ℕ) • ({0, 3} : Finset (ZMod 6)) = {0, 3} := by
    rw [two_nsmul]; decide
  have hst : ({0, 3} : Finset (ZMod 6)).addStab = {0, 3} := by
    ext x
    rw [mem_addStab ⟨0, by simp⟩]
    revert x
    decide
  refine ⟨{0, 3}, 2, ⟨0, by simp⟩, by norm_num, ?_, ?_⟩ <;> rw [h, hst] <;> decide

end Finset
