module

public import CodeLayer.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


/-!
# Growth facts for `PolyBounded`: a raw slot of a packed input is not polynomial

`PolyBounded` measures a function against the input's bit-length `Nat.size n`, and the value of a
natural number is exponential in its bit-length. This module makes that precise, in the one place
that needs the asymptotics of the exponential, so that the cost model and the gate library above
`CodeLayer/TimeCost.lean` do not import it.

* `exists_two_pow_gt_poly` — exponential beats every fixed polynomial: for all `C` and `k` some `j`
  has `C · (2j + 5) ^ k + C < 2 ^ j`.
* `unpair_snd_not_polyBounded` — a raw second-projection slot is not poly-bounded, which is why the
  raw `prec` closure `polyTime_prec` cannot have its iteration-count premise discharged.
* `not_polyBounded_id` — the identity is not poly-bounded.
-/


@[expose] public section

namespace TimeCost

open CodeSizeArith

open Asymptotics Filter in
/-- Exponential beats every fixed polynomial: for all `C k`, some `j` has `C·(2j+5)^k + C < 2^j`.
The elementary fact behind the blocker (a raw `unpair` slot is exponential in the input bit-length).
Proved by the `=o`-of-itself route. -/
theorem exists_two_pow_gt_poly (C k : ℕ) : ∃ j, C * (2 * j + 5) ^ k + C < 2 ^ j := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  -- `hcon : ∀ j, 2 ^ j ≤ C * (2 * j + 5) ^ k + C`
  have hnat : ∀ j : ℕ, 1 ≤ j → C * (2 * j + 5) ^ k + C ≤ C * (7 ^ k + 1) * j ^ k := by
    intro j hj
    have h1 : (2 * j + 5) ^ k ≤ 7 ^ k * j ^ k := by
      calc (2 * j + 5) ^ k ≤ (7 * j) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 7 ^ k * j ^ k := by rw [mul_pow]
    have h2 : 1 ≤ j ^ k := Nat.one_le_pow _ _ (by omega)
    calc C * (2 * j + 5) ^ k + C
        ≤ C * (7 ^ k * j ^ k) + C * j ^ k :=
          Nat.add_le_add (Nat.mul_le_mul (le_refl C) h1) (Nat.le_mul_of_pos_right C (by omega))
      _ = C * (7 ^ k + 1) * j ^ k := by ring
  have hbig : (fun j : ℕ => (2 : ℝ) ^ j) =O[atTop] (fun j : ℕ => (j : ℝ) ^ k) := by
    rw [isBigO_iff]
    refine ⟨((C * (7 ^ k + 1) : ℕ) : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hcast : (2 : ℝ) ^ j ≤ ((C * (7 ^ k + 1) : ℕ) : ℝ) * (j : ℝ) ^ k := by
      have hchain := le_trans (hcon j) (hnat j hj)
      calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((C * (7 ^ k + 1) * j ^ k : ℕ) : ℝ) := by exact_mod_cast hchain
        _ = ((C * (7 ^ k + 1) : ℕ) : ℝ) * (j : ℝ) ^ k := by push_cast; ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hcast
  have hlit : (fun j : ℕ => (j : ℝ) ^ k) =o[atTop] (fun j : ℕ => (2 : ℝ) ^ j) :=
    isLittleO_pow_const_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hself : (fun j : ℕ => (2 : ℝ) ^ j) =o[atTop] (fun j : ℕ => (2 : ℝ) ^ j) :=
    hbig.trans_isLittleO hlit
  have hhalf := hself.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨j, hj⟩ := hhalf.exists
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.norm_of_nonneg hpos.le] at hj
  linarith

/-- **The blocker.** A raw second-projection slot is NOT poly-bounded in the input bit-length, so
the `hiter` premise of `polyTime_prec` cannot be discharged for a genuine loop. Witness family:
`N = Nat.pair 0 (2^j)` has `Nat.size N + 1 ≤ 2j+5` (pairing is linear in the parts' bit-lengths,
`size_pair_le`) yet `N.unpair.2 = 2^j`, and `2^j` outgrows every polynomial in `2j+5`
(`exists_two_pow_gt_poly`). -/
theorem unpair_snd_not_polyBounded : ¬ PolyBounded (fun N => N.unpair.2) := by
  rintro ⟨C, k, h⟩
  obtain ⟨j, hj⟩ := exists_two_pow_gt_poly C k
  have hN := h (Nat.pair 0 (2 ^ j))
  simp only [Nat.unpair_pair] at hN
  -- `hN : 2 ^ j ≤ C * (Nat.size (Nat.pair 0 (2^j)) + 1) ^ k + C`
  have hsize : Nat.size (Nat.pair 0 (2 ^ j)) + 1 ≤ 2 * j + 5 := by
    have h1 := size_pair_le 0 (2 ^ j)
    have h2 : Nat.size (2 ^ j) ≤ j + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j))
    rw [Nat.size_zero] at h1
    omega
  have hmono : C * (Nat.size (Nat.pair 0 (2 ^ j)) + 1) ^ k + C ≤ C * (2 * j + 5) ^ k + C := by
    gcongr
  omega

/-- The identity is not poly-bounded: a value is exponential in its own bit-length, which
`unpair_snd_not_polyBounded` makes precise (the second projection is dominated by the identity). -/
theorem not_polyBounded_id : ¬ PolyBounded (fun n : ℕ => n) := fun h =>
  unpair_snd_not_polyBounded (PolyBounded.mono (fun N => Nat.unpair_right_le N) h)

end TimeCost
