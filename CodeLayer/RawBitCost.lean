module

public import Mathlib.Data.Nat.Size
public import CodeLayer.AdditiveComplexity
public import CodeLayer.BinaryConstant
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The price of a raw bit string in the additive model

A program of `CodeLayer/AdditiveComplexity.lean` computes from the input `0`, so every raw bit
string it uses must be carried inside the program itself, as a numeral built by a constant code.
This module prices that loading from below.

## What this establishes
* `elen_bconst_ge`: the binary constant `bconst n` costs at least `(9 + elen dbl)` bits per bit of
  `n` — its per-bit price is at least `9 + elen dbl` and (`elen_bconst_le`) at most
  `15 + elen dbl`, so no coefficient below `9 + elen dbl` is available from this loader.
* `sum_two_pow_neg_size`: the exact total `∑_{x < 2 ^ L} 2 ^ (-size x) = 1 + L / 2`, the harmonic
  growth of the weights `2 ^ (-size x)`.
* `exists_KE_gt_size_add`: **no loader whatever reads a raw bit string at unit coefficient with a
  bounded overhead** — for every constant `C` some natural `x` has `KE x > Nat.size x + C`. The
  weights `2 ^ (-KE x)` sum to at most one (`kraft_KE`), the weights `2 ^ (-size x)` do not.
* `code_weight_sum_le`, `card_codes_le`, `exists_KE_ge_of_card`: **the programs are fewer than
  `2 ^ L` of length `L` by an exponential factor.** The generating function of the additive
  encoding by `elen` is `T = x ^ 3 * (4 + 3 * T ^ 2 + T)`, whose radius is `1 / 1.994…`, above
  `1 / 2`; so for the fixed rationals `codeRadius > 1 / 2` and `codeWeightBound` the weights
  `codeRadius ^ elen c` sum to at most `codeWeightBound` over all programs, at most
  `codeWeightBound * (1 / codeRadius) ^ L` programs have length at most `L`, and any finite set
  of naturals contains one whose `KE` is at least `log (card / codeWeightBound)` to the base
  `1 / codeRadius`, which is `1.0043 …` times `log₂ card` minus a constant.
-/

@[expose] public section

namespace AdditiveComplexity

open Nat.Partrec Nat.Partrec.Code KolmogorovComplexity

/-- **The binary constant's per-bit price is at least `9 + elen dbl`**: each bit of `n` costs two
`comp` nodes (`6` bits), the doubling code `dbl`, and a low-bit code (`succ` or `id`, at least `3`).
Together with `elen_bconst_le` (at most `15 + elen dbl` per bit) this pins the loader's per-bit
coefficient between `9 + elen dbl` and `15 + elen dbl`. -/
theorem elen_bconst_ge (n : ℕ) : (9 + elen dbl) * Nat.size n ≤ elen (bconst n) := by
  induction n using bconst.induct with
  | case1 => simp
  | case2 n ih =>
    have hX : 3 ≤ elen (if (n + 1) % 2 = 0 then Code.id else Code.succ) := by
      split <;> decide
    rw [bconst, E_len_comp, E_len_comp, size_succ_div_two, Nat.mul_add, Nat.mul_one]
    omega

/-- **The exact total of the weights `2 ^ (-size x)` over the first `2 ^ L` naturals**:
`1 + L / 2`. Each block `[2 ^ k, 2 ^ (k + 1))` has `2 ^ k` members of `Nat.size` `k + 1`, so it
contributes exactly `1 / 2`. -/
theorem sum_two_pow_neg_size (L : ℕ) :
    ∑ x ∈ Finset.range (2 ^ L), (1 / 2 : ℝ) ^ Nat.size x = 1 + (L : ℝ) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    rw [hsplit, Finset.sum_range_add, ih]
    have hblock : ∀ x ∈ Finset.range (2 ^ L), (1 / 2 : ℝ) ^ Nat.size (2 ^ L + x)
        = (1 / 2 : ℝ) ^ (L + 1) := by
      intro x hx
      have hx' : x < 2 ^ L := Finset.mem_range.mp hx
      have h1 : Nat.size (2 ^ L + x) ≤ L + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
      have h2 : L < Nat.size (2 ^ L + x) := Nat.lt_size.mpr (by omega)
      rw [show Nat.size (2 ^ L + x) = L + 1 by omega]
    rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have hp : (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (L + 1) = 1 / 2 := by
      have h : (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (L + 1)
          = ((2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L) * (1 / 2) := by ring
        _ = 1 / 2 := by rw [h]; ring
    rw [hp]
    ring

/-- **No loader reads a raw bit string at unit coefficient with bounded overhead**: for every
constant `C` there is a natural `x` with `Nat.size x + C < KE x`. If `KE x ≤ Nat.size x + C` held
for all `x`, the weights `2 ^ (-KE x)` over the first `2 ^ L` naturals would total at least
`2 ^ (-C) · (1 + L / 2)` (`sum_two_pow_neg_size`), which exceeds `1` at `L = 2 ^ (C + 1)`, against
Kraft's inequality `kraft_KE`. So the additive overhead of describing an arbitrary `k`-bit numeral
is unbounded in `k`, whatever program shape carries it. -/
theorem exists_KE_gt_size_add (C : ℕ) : ∃ x : ℕ, Nat.size x + C < KE x := by
  by_contra hcon
  push Not at hcon
  set L : ℕ := 2 ^ (C + 1) with hL
  have hlow : ∀ x ∈ Finset.range (2 ^ L),
      (1 / 2 : ℝ) ^ C * (1 / 2 : ℝ) ^ Nat.size x ≤ (1 / 2 : ℝ) ^ KE x := by
    intro x _
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hcon x; omega)
  have hsum1 : (1 / 2 : ℝ) ^ C * (1 + (L : ℝ) / 2)
      ≤ ∑ x ∈ Finset.range (2 ^ L), (1 / 2 : ℝ) ^ KE x := by
    rw [← sum_two_pow_neg_size L, Finset.mul_sum]
    exact Finset.sum_le_sum hlow
  have hsum2 : ∑ x ∈ Finset.range (2 ^ L), (1 / 2 : ℝ) ^ KE x ≤ ∑' x : ℕ, (1 / 2 : ℝ) ^ KE x :=
    summable_two_pow_neg_KE.sum_le_tsum _ (fun x _ => by positivity)
  have hk := kraft_KE
  have hLcast : (L : ℝ) = 2 * (2 : ℝ) ^ C := by
    rw [hL]; push_cast; ring
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ C := by positivity
  have hone : (1 / 2 : ℝ) ^ C * (2 : ℝ) ^ C = 1 := by rw [← mul_pow]; norm_num
  have : (1 / 2 : ℝ) ^ C * (1 + (L : ℝ) / 2) = (1 / 2 : ℝ) ^ C + 1 := by
    rw [hLcast]
    have h2 : (1 / 2 : ℝ) ^ C * (1 + 2 * (2 : ℝ) ^ C / 2)
        = (1 / 2 : ℝ) ^ C + (1 / 2 : ℝ) ^ C * (2 : ℝ) ^ C := by ring
    rw [h2, hone]
  linarith

/-! ### The count of programs of a given length

The generating function `T (x) = ∑ x ^ elen c` of the additive encoding satisfies
`T = x ^ 3 * (4 + 3 * T ^ 2 + T)`: four base codes, three binary nodes (`pair`, `comp`, `prec`) and
one unary node (`rfind'`), each with a 3-bit opcode. The fixed rationals below satisfy the
corresponding inequality with `codeRadius` above `1 / 2`, so the weighted count of programs is
bounded at a radius beyond the one `kraft_KP_E` gives. -/

/-- The radius of the weights `codeRadius ^ elen c`: a rational strictly above `1 / 2` at which the
programs' weights still have a finite total (`code_weight_sum_le`). -/
noncomputable def codeRadius : ℝ := 1003 / 2000

/-- A bound on the total weight `∑ codeRadius ^ elen c` over all programs: a rational `T₀` with
`codeRadius ^ 3 * (4 + 3 * T₀ ^ 2 + T₀) ≤ T₀` (`codeRadius_cubic_le`). -/
noncomputable def codeWeightBound : ℝ := 231 / 200

private theorem half_lt_codeRadius : (1 / 2 : ℝ) < codeRadius := by
  unfold codeRadius; norm_num

theorem codeRadius_pos : 0 < codeRadius := by
  unfold codeRadius; norm_num

theorem codeRadius_lt_one : codeRadius < 1 := by
  unfold codeRadius; norm_num

theorem codeWeightBound_pos : 0 < codeWeightBound := by
  unfold codeWeightBound; norm_num

/-- **The fixed-point inequality of the generating function** at the chosen rationals:
`codeRadius ^ 3 * (4 + 3 * T₀ ^ 2 + T₀) ≤ T₀` for `T₀ = codeWeightBound`. -/
theorem codeRadius_cubic_le :
    codeRadius ^ 3 * (4 + 3 * codeWeightBound ^ 2 + codeWeightBound) ≤ codeWeightBound := by
  unfold codeRadius codeWeightBound; norm_num

open scoped Classical in
/-- The programs built in fewer than `d` rounds of node formation, as a finite set: nothing at
`d = 0`, and one round adds the four base codes and the codes with children from the previous
round. -/
private noncomputable def codesBelow : ℕ → Finset Code
  | 0 => ∅
  | d + 1 =>
    {Code.zero, Code.succ, Code.left, Code.right} ∪
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.pair p.1 p.2) ∪
        ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.comp p.1 p.2) ∪
          ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.prec p.1 p.2) ∪
            (codesBelow d).image Code.rfind')))

open scoped Classical in
private theorem mem_codesBelow_succ (d : ℕ) (c : Code) :
    c ∈ codesBelow (d + 1) ↔
      c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code) ∨
        (∃ p ∈ codesBelow d ×ˢ codesBelow d, Code.pair p.1 p.2 = c) ∨
        (∃ p ∈ codesBelow d ×ˢ codesBelow d, Code.comp p.1 p.2 = c) ∨
        (∃ p ∈ codesBelow d ×ˢ codesBelow d, Code.prec p.1 p.2 = c) ∨
        (∃ a ∈ codesBelow d, Code.rfind' a = c) := by
  rw [codesBelow]
  simp only [Finset.mem_union, Finset.mem_image]

open scoped Classical in
private theorem codesBelow_mono : Monotone codesBelow := by
  refine monotone_nat_of_le_succ fun d => ?_
  induction d with
  | zero => simp [codesBelow]
  | succ d ih =>
    intro c hc
    rw [mem_codesBelow_succ] at hc ⊢
    simp only [Finset.mem_product] at hc ⊢
    rcases hc with hc | ⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, ⟨h1, h2⟩, rfl⟩ | ⟨p, h1, rfl⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨p, ⟨ih h1, ih h2⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, ⟨ih h1, ih h2⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, ⟨ih h1, ih h2⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, ih h1, rfl⟩)))

open scoped Classical in
private theorem exists_mem_codesBelow (c : Code) : ∃ d, c ∈ codesBelow d := by
  induction c with
  | zero => exact ⟨1, by rw [mem_codesBelow_succ]; simp⟩
  | succ => exact ⟨1, by rw [mem_codesBelow_succ]; simp⟩
  | left => exact ⟨1, by rw [mem_codesBelow_succ]; simp⟩
  | right => exact ⟨1, by rw [mem_codesBelow_succ]; simp⟩
  | pair a b iha ihb =>
    obtain ⟨da, ha⟩ := iha
    obtain ⟨db, hb⟩ := ihb
    refine ⟨max da db + 1, ?_⟩
    rw [mem_codesBelow_succ]
    exact Or.inr (Or.inl ⟨(a, b), Finset.mem_product.mpr ⟨codesBelow_mono (le_max_left _ _) ha,
      codesBelow_mono (le_max_right _ _) hb⟩, rfl⟩)
  | comp a b iha ihb =>
    obtain ⟨da, ha⟩ := iha
    obtain ⟨db, hb⟩ := ihb
    refine ⟨max da db + 1, ?_⟩
    rw [mem_codesBelow_succ]
    exact Or.inr (Or.inr (Or.inl ⟨(a, b), Finset.mem_product.mpr
      ⟨codesBelow_mono (le_max_left _ _) ha, codesBelow_mono (le_max_right _ _) hb⟩, rfl⟩))
  | prec a b iha ihb =>
    obtain ⟨da, ha⟩ := iha
    obtain ⟨db, hb⟩ := ihb
    refine ⟨max da db + 1, ?_⟩
    rw [mem_codesBelow_succ]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(a, b), Finset.mem_product.mpr
      ⟨codesBelow_mono (le_max_left _ _) ha, codesBelow_mono (le_max_right _ _) hb⟩, rfl⟩)))
  | rfind' a iha =>
    obtain ⟨da, ha⟩ := iha
    refine ⟨da + 1, ?_⟩
    rw [mem_codesBelow_succ]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩)))

/-- The total weight of a union is at most the sum of the totals, for nonnegative weights. -/
private theorem sum_union_le_add {α : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (A B : Finset α) : ∑ a ∈ A ∪ B, w a ≤ ∑ a ∈ A, w a + ∑ a ∈ B, w a := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have h0 : 0 ≤ ∑ a ∈ A ∩ B, w a := Finset.sum_nonneg fun a _ => hw a
  linarith

open scoped Classical in
/-- A binary node adds three bits and the lengths of its two children, so the weights over the
codes it forms from a finite set `S` total `codeRadius ^ 3 * (∑ weights over S) ^ 2`. -/
private theorem sum_image_node (S : Finset Code) (f : Code → Code → Code)
    (hinj : ∀ a b a' b', f a b = f a' b' → a = a' ∧ b = b')
    (hlen : ∀ a b, elen (f a b) = 3 + elen a + elen b) :
    ∑ c ∈ (S ×ˢ S).image (fun p => f p.1 p.2), codeRadius ^ elen c
      = codeRadius ^ 3 * (∑ c ∈ S, codeRadius ^ elen c) ^ 2 := by
  rw [Finset.sum_image (fun p _ q _ h => Prod.ext (hinj _ _ _ _ h).1 (hinj _ _ _ _ h).2),
    Finset.sum_product, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hlen, pow_add, pow_add]
  ring

open scoped Classical in
private theorem sum_codesBelow_le (d : ℕ) :
    ∑ c ∈ codesBelow d, codeRadius ^ elen c ≤ codeWeightBound := by
  induction d with
  | zero => simpa [codesBelow] using codeWeightBound_pos.le
  | succ d ih =>
    have hw : ∀ c : Code, 0 ≤ codeRadius ^ elen c := fun c => by
      have := codeRadius_pos; positivity
    set S := ∑ c ∈ codesBelow d, codeRadius ^ elen c with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ => hw c
    have hpair := sum_image_node (codesBelow d) Code.pair
      (fun a b a' b' h => by simpa using h) E_len_pair
    have hcomp := sum_image_node (codesBelow d) Code.comp
      (fun a b a' b' h => by simpa using h) E_len_comp
    have hprec := sum_image_node (codesBelow d) Code.prec
      (fun a b a' b' h => by simpa using h) E_len_prec
    have hrf : ∑ c ∈ (codesBelow d).image Code.rfind', codeRadius ^ elen c
        = codeRadius ^ 3 * S := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h), hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [E_len_rfind', pow_add]
    have hbase : ∑ c ∈ ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code),
        codeRadius ^ elen c = 4 * codeRadius ^ 3 := by
      simp [elen_zero, elen_succ, elen_left, elen_right]
      ring
    have h1 := sum_union_le_add (fun c => codeRadius ^ elen c) hw
      ({Code.zero, Code.succ, Code.left, Code.right} : Finset Code)
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.pair p.1 p.2) ∪
        ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.comp p.1 p.2) ∪
          ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.prec p.1 p.2) ∪
            (codesBelow d).image Code.rfind')))
    have h2 := sum_union_le_add (fun c => codeRadius ^ elen c) hw
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.pair p.1 p.2))
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.comp p.1 p.2) ∪
          ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.prec p.1 p.2) ∪
            (codesBelow d).image Code.rfind'))
    have h3 := sum_union_le_add (fun c => codeRadius ^ elen c) hw
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.comp p.1 p.2))
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.prec p.1 p.2) ∪
            (codesBelow d).image Code.rfind')
    have h4 := sum_union_le_add (fun c => codeRadius ^ elen c) hw
      ((codesBelow d ×ˢ codesBelow d).image (fun p => Code.prec p.1 p.2))
      ((codesBelow d).image Code.rfind')
    have hmono : codeRadius ^ 3 * (4 + 3 * S ^ 2 + S)
        ≤ codeRadius ^ 3 * (4 + 3 * codeWeightBound ^ 2 + codeWeightBound) := by
      have := codeRadius_pos
      have : S ^ 2 ≤ codeWeightBound ^ 2 := pow_le_pow_left₀ hS0 ih 2
      gcongr
    have hstep : ∑ c ∈ codesBelow (d + 1), codeRadius ^ elen c
        ≤ codeRadius ^ 3 * (4 + 3 * S ^ 2 + S) := by
      rw [codesBelow]
      nlinarith [hbase, hpair, hcomp, hprec, hrf, h1, h2, h3, h4]
    exact hstep.trans (hmono.trans codeRadius_cubic_le)

open scoped Classical in
private theorem sum_finset_le (F : Finset Code) :
    ∑ c ∈ F, codeRadius ^ elen c ≤ codeWeightBound := by
  choose d hd using exists_mem_codesBelow
  have hsub : F ⊆ codesBelow (F.sup d) := fun c hc =>
    codesBelow_mono (Finset.le_sup hc) (hd c)
  have hw : ∀ c ∈ codesBelow (F.sup d), 0 ≤ codeRadius ^ elen c := fun c _ => by
    have := codeRadius_pos; positivity
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c hc _ => hw c hc).trans
    (sum_codesBelow_le _)

/-- **The weights `codeRadius ^ elen c` are summable, with total at most `codeWeightBound`**, over
all programs: the programs of `elen` below any depth form a finite set whose total the fixed-point
inequality `codeRadius_cubic_le` keeps below `codeWeightBound`, by induction on the depth — one more
round of node formation turns a total `S ≤ codeWeightBound` into at most
`codeRadius ^ 3 * (4 + 3 * S ^ 2 + S)`. This is the counting form of the generating function
`T = x ^ 3 * (4 + 3 * T ^ 2 + T)` of the encoding, whose radius lies above `1 / 2`
(`half_lt_codeRadius`); it is not an instance of Kraft's inequality, which stops at `1 / 2`. -/
theorem code_weight_sum_le :
    Summable (fun c : Code => codeRadius ^ elen c) ∧
      ∑' c : Code, codeRadius ^ elen c ≤ codeWeightBound := by
  have hw : (0 : Code → ℝ) ≤ fun c => codeRadius ^ elen c := fun c => by
    have := codeRadius_pos; positivity
  exact ⟨summable_of_sum_le hw sum_finset_le, Real.tsum_le_of_sum_le hw sum_finset_le⟩

/-- **Fewer than `2 ^ L` programs of length `L`, by an exponential factor**: a finite set of
programs all of `elen` at most `L` has at most `codeWeightBound * (1 / codeRadius) ^ L` members.
Each member weighs at least `codeRadius ^ L` (`codeRadius < 1`), and the weights total at most
`codeWeightBound` (`code_weight_sum_le`). Since `1 / codeRadius < 2`, the bound is below
`2 ^ L` times a constant for every `L`: the converse direction of Kraft's inequality for a fixed
grammar, at the radius of its generating function. -/
theorem card_codes_le (F : Finset Code) (L : ℕ) (hF : ∀ c ∈ F, elen c ≤ L) :
    (F.card : ℝ) ≤ codeWeightBound * (1 / codeRadius) ^ L := by
  have hr := codeRadius_pos
  have hr1 := codeRadius_lt_one
  have hlow : ∀ c ∈ F, codeRadius ^ L ≤ codeRadius ^ elen c := fun c hc =>
    pow_le_pow_of_le_one hr.le hr1.le (hF c hc)
  have h1 : (F.card : ℝ) * codeRadius ^ L ≤ codeWeightBound := by
    calc (F.card : ℝ) * codeRadius ^ L = ∑ _c ∈ F, codeRadius ^ L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ F, codeRadius ^ elen c := Finset.sum_le_sum hlow
      _ ≤ codeWeightBound := sum_finset_le F
  have hpos : 0 < codeRadius ^ L := pow_pos hr L
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact h1

/-- **Some member of every finite set of naturals is costly to describe**: a nonempty finite set
`S` of naturals has a member `x` with `S.card ≤ codeWeightBound * (1 / codeRadius) ^ KE x`. Take
the member of greatest `KE`, say `L`; the shortest programs of the members are `S.card` distinct
programs (`minCode_E_injective`) all of `elen` at most `L`, which `card_codes_le` bounds. So the
least description length of a set of `N` naturals is at least `log (N / codeWeightBound)` to the
base `1 / codeRadius`, a constant multiple `1.0043 …` of `log₂ N` beyond the bit-count of Kraft's
inequality (`kraft_KE`), up to the additive constant. -/
theorem exists_KE_ge_of_card (S : Finset ℕ) (hS : S.Nonempty) :
    ∃ x ∈ S, (S.card : ℝ) ≤ codeWeightBound * (1 / codeRadius) ^ KE x := by
  classical
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup S hS KE
  refine ⟨x, hx, ?_⟩
  have hminj : Function.Injective minCode := minCode_E_injective.of_comp
  have hcard : (S.image minCode).card = S.card := Finset.card_image_of_injective _ hminj
  have := card_codes_le (S.image minCode) (KE x) (by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    rw [elen_minCode]
    exact (Finset.le_sup (f := KE) hy).trans hxmax.le)
  rwa [hcard] at this

end AdditiveComplexity
