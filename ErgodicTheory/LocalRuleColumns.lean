module

public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
public import ErgodicTheory.DrivenColumns
import all ErgodicTheory.DrivenColumns

/-!
# Columns of a local rule on the line

A local rule `f : Q → Q → Q → Q` acts on every configuration `ℤ → Q` of the line by
`step f x i = f (x (i - 1)) (x i) (x (i + 1))`. The column at a cell `i` along the orbit of `x` is
`t ↦ (step f)^[t] x i`. Nothing here asks for quiescence or finite support unless a statement says
so; the carrier is a type `Q` and all configurations.

## Main results

* `step`, `column`, `window` — the rule on all configurations, the column at a cell along an
  orbit, and the width-`n` window of cells `a, …, a + n - 1` read all at once.
* `eventuallyPeriodic_window_iff` — for finite `Q`, a width-`(m + 1)` window is eventually periodic
  iff its two boundary columns are, by `DrivenColumns.eventuallyPeriodic_of_driven` on the window.
* `eventuallyPeriodic_column_between` — **the driven interior**: for finite `Q`, any rule and any
  configuration, columns at `a` and `b` eventually periodic force the column at every `i` with
  `a ≤ i ≤ b` eventually periodic (Jen 1990, §3);
  `eventuallyPeriodic_column_between_nonvacuous` meets its four hypotheses at once.
* `eventuallyPeriodic_column_unique_of_left_injective` and
  `eventuallyPeriodic_column_unique_of_right_injective` — **at most one eventually periodic
  column**: for a rule injective in its left (right) variable whose left (right) border moves, a
  configuration quiescent to the left (right) of a non-quiescent cell has at most one cell whose
  column is eventually periodic (Jen 1990, Proposition 3, credited there to Jen 1986);
  `eventuallyPeriodic_column_unique_of_left_injective_nonvacuous` meets its seven hypotheses at
  once and `eventuallyPeriodic_column_unique_of_left_injective_guard` shows the border hypothesis
  load-bearing.
* `rule90`, `iterate_two_pow_step90` — **`2 ^ j` steps of rule `90` in one identity**
  (Wolfram 1983): over `ZMod 2` the iterate is
  `x (i - 2 ^ j) + x (i + 2 ^ j)`, by repeated doubling-cancellation, with no binomial coefficient.
* `iterate_two_pow_step_linear` — **`2 ^ j` steps of any linear rule in one identity**: over
  `ZMod 2` the iterate of `α * a + β * b + γ * c` is
  `α * x (i - 2 ^ j) + β * x i + γ * x (i + 2 ^ j)` (the Frobenius identity in characteristic two,
  Martin, Odlyzko & Wolfram 1984, Eq. (A.4)); rule `90` is the case `(1, 0, 1)`.
* `iterate_three_pow_step_linear` — **`3 ^ j` steps of any linear rule over `ZMod 3` in one
  identity**: the iterate of `α * a + β * b + γ * c` is
  `α * x (i - 3 ^ j) + β * x i + γ * x (i + 3 ^ j)` (the Frobenius identity in characteristic
  three, the analogue of the previous one).
* `iterate_step_eq_zero_of_gt` / `iterate_step_eq_zero_of_lt` — a quiescent rule keeps a
  configuration that vanishes past a bound vanishing past that bound moved by the elapsed time.
* `column_step90_single_one_live` / `column_step90_single_one_dead_between` — from the single seed
  `Pi.single 0 1`, the column of rule `90` at cell `1` reads `1` at every stage `2 ^ (j + 1) - 1`
  and `0` at every stage `2 ^ j + r` with `r < 2 ^ j - 1`.
* `not_eventuallyPeriodic_column_step90_single_one` — **that column is not eventually periodic**:
  the gaps between its live stages grow without bound (Jen 1990, Proposition 2).
-/

@[expose] public section

namespace LocalRuleColumns

open private eventuallyPeriodic_shift eventuallyPeriodic_apply_add_mul
  from ErgodicTheory.DrivenColumns

variable {Q : Type*}

/-- **A local rule on every configuration of the line**: the new value at `i` is
`f` applied to the values at `i - 1`, `i` and `i + 1`. -/
def step (f : Q → Q → Q → Q) (x : ℤ → Q) : ℤ → Q :=
  fun i => f (x (i - 1)) (x i) (x (i + 1))

/-- **The column** at cell `i`: the value read at `i` at stage `t` along the orbit of `x`. -/
def column (f : Q → Q → Q → Q) (x : ℤ → Q) (i : ℤ) : ℕ → Q :=
  fun t => (step f)^[t] x i

/-- **The width-`n` window**: cells `a, a + 1, …, a + n - 1`, read all at once along the orbit. -/
def window (f : Q → Q → Q → Q) (x : ℤ → Q) (a : ℤ) (n : ℕ) : ℕ → (Fin n → Q) :=
  fun t j => (step f)^[t] x (a + ((j : ℕ) : ℤ))

/-- The window's own driven step: the two boundary cells (`j = 0`, `j = m`) are read off directly
from the pair of external inputs, and every interior cell follows the rule from its two
window-internal neighbours. -/
private def windowStep (f : Q → Q → Q → Q) (m : ℕ) :
    (Fin (m + 1) → Q) → (Q × Q) → (Fin (m + 1) → Q) :=
  fun w p j =>
    if hj0 : (j : ℕ) = 0 then p.1
    else if hjm : (j : ℕ) = m then p.2
    else f (w ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩) (w j)
           (w ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

/-- **The window form**: over a finite carrier, the whole
width-`(m + 1)` window is eventually periodic iff its two boundary columns are. Forward, two
projections. Backward, `DrivenColumns.eventuallyPeriodic_of_driven` on the window itself: the pair
of boundary columns, shifted one step ahead, is the driving input, and the window's own recursion
matches `windowStep` exactly. -/
theorem eventuallyPeriodic_window_iff [Finite Q] (f : Q → Q → Q → Q) (x : ℤ → Q) (a : ℤ) (m : ℕ) :
    DrivenColumns.EventuallyPeriodic (window f x a (m + 1)) ↔
      DrivenColumns.EventuallyPeriodic (column f x a) ∧
      DrivenColumns.EventuallyPeriodic (column f x (a + (m : ℤ))) := by
  constructor
  · intro hW
    refine ⟨?_, ?_⟩
    · have h := DrivenColumns.eventuallyPeriodic_comp hW (fun w : Fin (m + 1) → Q => w 0)
      have heq : (fun w : Fin (m + 1) → Q => w 0) ∘ window f x a (m + 1) = column f x a := by
        funext t
        simp [window, column]
      rwa [heq] at h
    · have h := DrivenColumns.eventuallyPeriodic_comp hW
        (fun w : Fin (m + 1) → Q => w (Fin.last m))
      have heq : (fun w : Fin (m + 1) → Q => w (Fin.last m)) ∘ window f x a (m + 1)
          = column f x (a + (m : ℤ)) := by
        funext t
        simp [window, column, Fin.last]
      rwa [heq] at h
  · rintro ⟨ha, hb⟩
    have hu : DrivenColumns.EventuallyPeriodic
        (fun t => (column f x a (t + 1), column f x (a + (m : ℤ)) (t + 1))) :=
      DrivenColumns.eventuallyPeriodic_pair (eventuallyPeriodic_shift ha 1)
        (eventuallyPeriodic_shift hb 1)
    have hstep : ∃ N, ∀ t, N ≤ t →
        window f x a (m + 1) (t + 1)
          = windowStep f m (window f x a (m + 1) t)
              (column f x a (t + 1), column f x (a + (m : ℤ)) (t + 1)) := by
      refine ⟨0, fun t _ => ?_⟩
      funext j
      simp only [window, windowStep]
      split_ifs with hj0 hjm
      · rw [hj0]
        simp [column]
      · rw [hjm]
        simp [column]
      · have hjge : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.mpr hj0
        have e1 : a + ((j : ℕ) : ℤ) - 1 = a + (((j : ℕ) - 1 : ℕ) : ℤ) := by
          push_cast [hjge]; ring
        have e2 : a + ((j : ℕ) : ℤ) + 1 = a + (((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [← e1, ← e2, Function.iterate_succ_apply']
        rfl
    exact DrivenColumns.eventuallyPeriodic_of_driven (windowStep f m) hu hstep

/-- **The driven interior, between two settled columns**:
over a finite carrier, for any rule and any configuration, if the columns at `a` and `b` are each
eventually periodic, so is the column at every `i` with `a ≤ i ≤ b`. `i` sits inside the
width-`(b - a + 1)` window based at `a`, whose two boundary columns are exactly the hypotheses, and
`i`'s column is one coordinate projection of that window. -/
theorem eventuallyPeriodic_column_between [Finite Q] (f : Q → Q → Q → Q) (x : ℤ → Q) {a b i : ℤ}
    (ha : DrivenColumns.EventuallyPeriodic (column f x a))
    (hb : DrivenColumns.EventuallyPeriodic (column f x b))
    (hai : a ≤ i) (hib : i ≤ b) :
    DrivenColumns.EventuallyPeriodic (column f x i) := by
  set m : ℕ := (b - a).toNat with hm_def
  have hab : a + (m : ℤ) = b := by omega
  have hb' : DrivenColumns.EventuallyPeriodic (column f x (a + (m : ℤ))) := by
    rw [hab]; exact hb
  have hW : DrivenColumns.EventuallyPeriodic (window f x a (m + 1)) :=
    (eventuallyPeriodic_window_iff f x a m).mpr ⟨ha, hb'⟩
  set k : ℕ := (i - a).toNat with hk_def
  have hklt : k < m + 1 := by omega
  have hik : a + (k : ℤ) = i := by omega
  have h := DrivenColumns.eventuallyPeriodic_comp hW (fun w : Fin (m + 1) → Q => w ⟨k, hklt⟩)
  have heq : (fun w : Fin (m + 1) → Q => w ⟨k, hklt⟩) ∘ window f x a (m + 1) = column f x i := by
    funext t
    change window f x a (m + 1) t ⟨k, hklt⟩ = column f x i t
    simp only [window, column]
    rw [hik]
  rwa [heq] at h

/-- The joint-satisfiability witness for `eventuallyPeriodic_column_between`'s four hypotheses: the
carrier `Bool`, the rule that keeps the middle value, the constant configuration, and the cells
`a = -1`, `i = 0`, `b = 1`. -/
theorem eventuallyPeriodic_column_between_nonvacuous :
    DrivenColumns.EventuallyPeriodic
        (column (fun (_ b _ : Bool) => b) (fun _ : ℤ => true) (-1)) ∧
      DrivenColumns.EventuallyPeriodic
        (column (fun (_ b _ : Bool) => b) (fun _ : ℤ => true) 1) ∧
      (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by
  have hfix : step (fun (_ b _ : Bool) => b) (fun _ : ℤ => true) = fun _ : ℤ => true := rfl
  have hcol : ∀ i : ℤ, DrivenColumns.EventuallyPeriodic
      (column (fun (_ b _ : Bool) => b) (fun _ : ℤ => true) i) := fun i =>
    ⟨1, 0, one_pos, fun u _ => by
      simp only [column, Function.iterate_fixed hfix]⟩
  exact ⟨hcol _, hcol _, by norm_num, by norm_num⟩

/-! ## At most one eventually periodic column -/

/-- The recursion of the columns: the column at `k` one stage on is the rule applied to the
columns at `k - 1`, `k` and `k + 1`. -/
private theorem column_succ (f : Q → Q → Q → Q) (x : ℤ → Q) (k : ℤ) (t : ℕ) :
    column f x k (t + 1) = f (column f x (k - 1) t) (column f x k t) (column f x (k + 1) t) := by
  simp only [column]
  rw [Function.iterate_succ_apply']
  rfl

/-- **The left border moves**: if a configuration is quiescent to the left of the cell `m` and not
at it, then at stage `t` it is quiescent to the left of `m - t` and not at `m - t`, provided a
quiescent pair followed by a non-quiescent value gives a non-quiescent value. -/
private theorem iterate_step_border (f : Q → Q → Q → Q) (q : Q) (hq : f q q q = q)
    (hmove : ∀ c, c ≠ q → f q q c ≠ q) (x : ℤ → Q) (m : ℤ) (hx : ∀ i, i < m → x i = q)
    (hm : x m ≠ q) :
    ∀ t : ℕ, (∀ k : ℤ, k < m - (t : ℤ) → ((step f)^[t] x) k = q) ∧
      ((step f)^[t] x) (m - (t : ℤ)) ≠ q := by
  intro t
  induction t with
  | zero => exact ⟨fun k hk => hx k (by simpa using hk), by simpa using hm⟩
  | succ t ih =>
      obtain ⟨hlt, hne⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨fun k hk => ?_, ?_⟩
      · change f (((step f)^[t] x) (k - 1)) (((step f)^[t] x) k) (((step f)^[t] x) (k + 1)) = q
        rw [hlt (k - 1) (by push_cast at hk; omega), hlt k (by push_cast at hk; omega),
          hlt (k + 1) (by push_cast at hk; omega)]
        exact hq
      · change f (((step f)^[t] x) (m - ((t + 1 : ℕ) : ℤ) - 1))
          (((step f)^[t] x) (m - ((t + 1 : ℕ) : ℤ)))
          (((step f)^[t] x) (m - ((t + 1 : ℕ) : ℤ) + 1)) ≠ q
        have e1 : m - ((t + 1 : ℕ) : ℤ) - 1 = m - (t : ℤ) - 2 := by push_cast; ring
        have e2 : m - ((t + 1 : ℕ) : ℤ) = m - (t : ℤ) - 1 := by push_cast; ring
        have e3 : m - ((t + 1 : ℕ) : ℤ) + 1 = m - (t : ℤ) := by push_cast; ring
        rw [e3, e1, e2, hlt (m - (t : ℤ) - 2) (by omega), hlt (m - (t : ℤ) - 1) (by omega)]
        exact hmove _ hne

/-- **Two eventually periodic columns, the left one first, cannot both occur**, for a rule
injective in its left variable whose left border moves: if the columns at `i < j` are both
eventually periodic, a contradiction. The columns at `i` and `i + 1` share a period `P` from a
threshold `N` (`eventuallyPeriodic_column_between`, `DrivenColumns.eventuallyPeriodic_pair`); the
column at `k - 1` is determined by the columns at `k` and `k + 1` through the injectivity, so every
column at a cell at most `i` has that period from `N`; and the column far enough to the left reads
the quiescent value at every stage before the border arrives, which the period carries to the
stage the border does arrive. -/
private theorem false_of_lt_of_left_injective [Finite Q] (f : Q → Q → Q → Q) (q : Q)
    (hq : f q q q = q) (hinj : ∀ b c, Function.Injective fun a => f a b c)
    (hmove : ∀ c, c ≠ q → f q q c ≠ q)
    (x : ℤ → Q) (m : ℤ) (hx : ∀ i, i < m → x i = q) (hm : x m ≠ q) {i j : ℤ}
    (hi : DrivenColumns.EventuallyPeriodic (column f x i))
    (hj : DrivenColumns.EventuallyPeriodic (column f x j)) (hij : i < j) : False := by
  have hi1 : DrivenColumns.EventuallyPeriodic (column f x (i + 1)) :=
    eventuallyPeriodic_column_between f x hi hj (by omega) (by omega)
  obtain ⟨P, N, hP, hper⟩ := DrivenColumns.eventuallyPeriodic_pair hi hi1
  have hperi : ∀ t, N ≤ t → column f x i (t + P) = column f x i t := fun t ht =>
    congrArg Prod.fst (hper t ht)
  have hperi1 : ∀ t, N ≤ t → column f x (i + 1) (t + P) = column f x (i + 1) t := fun t ht =>
    congrArg Prod.snd (hper t ht)
  have key : ∀ k : ℤ, (∀ t, N ≤ t → column f x k (t + P) = column f x k t) →
      (∀ t, N ≤ t → column f x (k + 1) (t + P) = column f x (k + 1) t) →
      ∀ t, N ≤ t → column f x (k - 1) (t + P) = column f x (k - 1) t := by
    intro k hk hk1 t ht
    have e1 := column_succ f x k (t + P)
    have e2 := column_succ f x k t
    have e3 : column f x k (t + P + 1) = column f x k (t + 1) := by
      rw [show t + P + 1 = (t + 1) + P from by ring]
      exact hk (t + 1) (by omega)
    rw [hk t ht, hk1 t ht] at e1
    exact hinj (column f x k t) (column f x (k + 1) t) (e1.symm.trans (e3.trans e2))
  have hdown : ∀ n : ℕ,
      (∀ t, N ≤ t → column f x (i - (n : ℤ)) (t + P) = column f x (i - (n : ℤ)) t) ∧
      (∀ t, N ≤ t → column f x (i - (n : ℤ) + 1) (t + P) = column f x (i - (n : ℤ) + 1) t) := by
    intro n
    induction n with
    | zero =>
        rw [Nat.cast_zero, sub_zero]
        exact ⟨hperi, hperi1⟩
    | succ n ih =>
        obtain ⟨h0, h1⟩ := ih
        have e1 : i - ((n + 1 : ℕ) : ℤ) = i - (n : ℤ) - 1 := by push_cast; ring
        have e2 : i - ((n + 1 : ℕ) : ℤ) + 1 = i - (n : ℤ) := by push_cast; ring
        rw [e2, e1]
        exact ⟨key _ h0 h1, h0⟩
  have hall : ∀ k : ℤ, k ≤ i →
      ∀ t, N ≤ t → column f x k (t + P) = column f x k t := by
    intro k hk
    have h := (hdown (i - k).toNat).1
    have e : i - (((i - k).toNat : ℕ) : ℤ) = k := by omega
    rwa [e] at h
  -- the border, far to the left of `i`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = N + P + (m - i).toNat := ⟨_, rfl⟩
  have hper' := hall (m - (n : ℤ)) (by omega)
  have hd := Nat.div_add_mod (n - N) P
  have hs : (n - N) % P < P := Nat.mod_lt _ hP
  have hmul : (n - N) / P * P = P * ((n - N) / P) := Nat.mul_comm _ _
  generalize (n - N) / P = r at hd hmul
  generalize (n - N) % P = s at hd hs
  have hperr := eventuallyPeriodic_apply_add_mul hper' (N + s) (by omega) r
  have hnr : n = N + s + r * P := by omega
  obtain ⟨hq0, _⟩ := iterate_step_border f q hq hmove x m hx hm (N + s)
  obtain ⟨_, hne⟩ := iterate_step_border f q hq hmove x m hx hm n
  have hlt : column f x (m - (n : ℤ)) (N + s) = q :=
    hq0 (m - (n : ℤ)) (by omega)
  rw [← hnr, hlt] at hperr
  exact hne hperr

/-- **At most one eventually periodic column, at a rule injective in its left variable**
(Jen 1990, Proposition 3, credited there to Jen 1986): over a finite carrier `Q` with a quiescent
value `q` (`f q q q = q`), take a rule that is injective in its left variable whenever the middle
and right variables are fixed (`hinj`) and whose left border moves, a quiescent pair followed by a
non-quiescent value giving a non-quiescent value (`hmove`). If a configuration is quiescent to the
left of a cell `m` and not at it, two cells whose columns are eventually periodic are the same
cell. The columns at `i < j` and the cell in between are eventually periodic by
`eventuallyPeriodic_column_between`; the column at `k - 1` is determined by those at `k` and
`k + 1` through the injectivity, which carries the period leftwards cell by cell; and far to the
left the column reads the quiescent value up to the stage at which the border arrives, where it
reads a non-quiescent one, which the period forbids. -/
theorem eventuallyPeriodic_column_unique_of_left_injective [Finite Q] (f : Q → Q → Q → Q) (q : Q)
    (hq : f q q q = q) (hinj : ∀ b c, Function.Injective fun a => f a b c)
    (hmove : ∀ c, c ≠ q → f q q c ≠ q)
    (x : ℤ → Q) (m : ℤ) (hx : ∀ i, i < m → x i = q) (hm : x m ≠ q) {i j : ℤ}
    (hi : DrivenColumns.EventuallyPeriodic (column f x i))
    (hj : DrivenColumns.EventuallyPeriodic (column f x j)) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact false_of_lt_of_left_injective f q hq hinj hmove x m hx hm hi hj h
  · exact false_of_lt_of_left_injective f q hq hinj hmove x m hx hm hj hi h

/-- The rule read in a mirror: the rule with its outer variables exchanged, on the configuration
read backwards. -/
private theorem iterate_step_reflect (f : Q → Q → Q → Q) (x : ℤ → Q) :
    ∀ t : ℕ, (step fun a b c => f c b a)^[t] (fun k => x (-k))
      = fun k => ((step f)^[t] x) (-k) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext k
      simp only [step]
      rw [show -(k - 1) = -k + 1 from by ring, show -(k + 1) = -k - 1 from by ring]

/-- **At most one eventually periodic column, at a rule injective in its right variable**, the
mirror of `eventuallyPeriodic_column_unique_of_left_injective` (Jen 1990, Proposition 3): the
configuration read backwards under the rule with its outer variables exchanged has the same
columns at the opposite cells. -/
theorem eventuallyPeriodic_column_unique_of_right_injective [Finite Q] (f : Q → Q → Q → Q) (q : Q)
    (hq : f q q q = q) (hinj : ∀ a b, Function.Injective fun c => f a b c)
    (hmove : ∀ a, a ≠ q → f a q q ≠ q)
    (x : ℤ → Q) (m : ℤ) (hx : ∀ i, m < i → x i = q) (hm : x m ≠ q) {i j : ℤ}
    (hi : DrivenColumns.EventuallyPeriodic (column f x i))
    (hj : DrivenColumns.EventuallyPeriodic (column f x j)) : i = j := by
  have hcol : ∀ k : ℤ, column (fun a b c => f c b a) (fun k => x (-k)) (-k) = column f x k := by
    intro k
    funext t
    simp only [column]
    rw [iterate_step_reflect f x t]
    simp
  have hi' : DrivenColumns.EventuallyPeriodic
      (column (fun a b c => f c b a) (fun k => x (-k)) (-i)) := by rw [hcol]; exact hi
  have hj' : DrivenColumns.EventuallyPeriodic
      (column (fun a b c => f c b a) (fun k => x (-k)) (-j)) := by rw [hcol]; exact hj
  have h := eventuallyPeriodic_column_unique_of_left_injective (fun a b c => f c b a) q hq
    (fun b c => hinj c b) (fun c hc => hmove c hc) (fun k => x (-k)) (-m)
    (fun k hk => hx (-k) (by omega)) (by simpa using hm) hi' hj'
  omega

/-- **The border hypothesis is load-bearing**: at the rule `fun a _ _ => a` over `ZMod 2` (the
shift to the right) with `q = 0` and the single seed `Pi.single 0 1`, the quiescence, the
injectivity in the left variable and the two quiescence conditions on the configuration hold, the
columns at the cells `0` and `1` are both eventually periodic, and the cells differ; the left
border does not move, the shift sending a quiescent pair followed by `1` to `0`. -/
theorem eventuallyPeriodic_column_unique_of_left_injective_guard :
    (fun (a : ZMod 2) (_ _ : ZMod 2) => a) 0 0 0 = 0 ∧
      (∀ b c : ZMod 2, Function.Injective fun a => (fun (a : ZMod 2) (_ _ : ZMod 2) => a) a b c) ∧
      (∀ i : ℤ, i < 0 → (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) i = 0) ∧
      (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 0 ≠ 0 ∧
      DrivenColumns.EventuallyPeriodic
        (column (fun (a : ZMod 2) (_ _ : ZMod 2) => a)
          (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 0) ∧
      DrivenColumns.EventuallyPeriodic
        (column (fun (a : ZMod 2) (_ _ : ZMod 2) => a)
          (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 1) ∧
      (0 : ℤ) ≠ 1 ∧
      ¬ ∀ c : ZMod 2, c ≠ 0 → (fun (a : ZMod 2) (_ _ : ZMod 2) => a) 0 0 c ≠ 0 := by
  -- the shift moves every cell one place to the right
  have hshift : ∀ t : ℕ, ∀ k : ℤ,
      ((step fun (a : ZMod 2) (_ _ : ZMod 2) => a)^[t]
        (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) k
        = (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) (k - t) := by
    intro t
    induction t with
    | zero => intro k; simp
    | succ t ih =>
        intro k
        rw [Function.iterate_succ_apply']
        simp only [step]
        rw [ih (k - 1)]
        congr 1
        push_cast; ring
  refine ⟨by decide, fun b c a a' h => h, fun i hi => ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · exact Pi.single_eq_of_ne (by omega) _
  · rw [Pi.single_eq_same]; decide
  · refine ⟨1, 1, one_pos, fun u hu => ?_⟩
    simp only [column, hshift]
    rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]
  · refine ⟨1, 2, one_pos, fun u hu => ?_⟩
    simp only [column, hshift]
    rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]
  · intro h
    exact h 1 (by decide) (by decide)

/-! ## Rule `90`: the doubling identity -/

/-- **Rule `90`** over `ZMod 2`: the new value is the sum of the two outer neighbours. -/
abbrev rule90 : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 := fun a _ c => a + c

/-- **`2 ^ j` steps of rule `90`, in one identity**: pure
`ZMod 2` cancellation of the doubled middle term, no binomial coefficient and no Lucas' theorem,
and no finiteness of support. -/
theorem iterate_two_pow_step90 :
    ∀ (j : ℕ) (x : ℤ → ZMod 2) (i : ℤ),
      ((step rule90) ^[2 ^ j] x) i = x (i - 2 ^ j) + x (i + 2 ^ j) := by
  intro j
  induction j with
  | zero =>
      intro x i
      change step rule90 x i = x (i - (2 : ℤ) ^ (0 : ℕ)) + x (i + (2 : ℤ) ^ (0 : ℕ))
      norm_num [step]
  | succ j ih =>
      intro x i
      have hiter : (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      rw [hiter, Function.iterate_add_apply, ih ((step rule90) ^[2 ^ j] x) i,
        ih x (i - (2 : ℤ) ^ j), ih x (i + (2 : ℤ) ^ j)]
      have hpow : (2 : ℤ) ^ (j + 1) = (2 : ℤ) ^ j + (2 : ℤ) ^ j := by rw [pow_succ]; ring
      have e1 : i - (2 : ℤ) ^ j - (2 : ℤ) ^ j = i - (2 : ℤ) ^ (j + 1) := by rw [hpow]; ring
      have e2 : i - (2 : ℤ) ^ j + (2 : ℤ) ^ j = i := by ring
      have e3 : i + (2 : ℤ) ^ j - (2 : ℤ) ^ j = i := by ring
      have e4 : i + (2 : ℤ) ^ j + (2 : ℤ) ^ j = i + (2 : ℤ) ^ (j + 1) := by rw [hpow]; ring
      rw [e1, e2, e3, e4]
      have hcollapse : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
      exact hcollapse (x (i - (2 : ℤ) ^ (j + 1))) (x i) (x (i + (2 : ℤ) ^ (j + 1)))

/-- **`2 ^ j` steps of a linear rule, in one identity**: the Frobenius identity in characteristic
two (Martin, Odlyzko & Wolfram 1984, Eq. (A.4); at rule `90` Wolfram 1983), with no finiteness
of support — the combination of the three cells returns as the same combination of the cells
`2 ^ j` away, the cross terms cancelling. Rule `90` is the case `(1, 0, 1)`
(`iterate_two_pow_step90`). This is the identity under which rule `60` reproduces every finite
pattern (Amoroso & Cooper 1971, Theorem 1). -/
theorem iterate_two_pow_step_linear (α β γ : ZMod 2) :
    ∀ (j : ℕ) (x : ℤ → ZMod 2) (i : ℤ),
      ((step fun a b c => α * a + β * b + γ * c) ^[2 ^ j] x) i =
        α * x (i - 2 ^ j) + β * x i + γ * x (i + 2 ^ j) := by
  intro j
  induction j with
  | zero =>
      intro x i
      change step (fun a b c => α * a + β * b + γ * c) x i =
        α * x (i - (2 : ℤ) ^ (0 : ℕ)) + β * x i + γ * x (i + (2 : ℤ) ^ (0 : ℕ))
      norm_num [step]
  | succ j ih =>
      intro x i
      have hiter : (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      rw [hiter, Function.iterate_add_apply,
        ih ((step fun a b c => α * a + β * b + γ * c) ^[2 ^ j] x) i,
        ih x (i - (2 : ℤ) ^ j), ih x i, ih x (i + (2 : ℤ) ^ j)]
      have hpow : (2 : ℤ) ^ (j + 1) = (2 : ℤ) ^ j + (2 : ℤ) ^ j := by rw [pow_succ]; ring
      have e1 : i - (2 : ℤ) ^ j - (2 : ℤ) ^ j = i - (2 : ℤ) ^ (j + 1) := by rw [hpow]; ring
      have e2 : i - (2 : ℤ) ^ j + (2 : ℤ) ^ j = i := by ring
      have e3 : i + (2 : ℤ) ^ j - (2 : ℤ) ^ j = i := by ring
      have e4 : i + (2 : ℤ) ^ j + (2 : ℤ) ^ j = i + (2 : ℤ) ^ (j + 1) := by rw [hpow]; ring
      rw [e1, e2, e3, e4]
      have hc : ∀ α β γ x y z u v : ZMod 2, α * (α * x + β * y + γ * z) +
          β * (α * y + β * z + γ * u) + γ * (α * z + β * u + γ * v) =
            α * x + β * z + γ * v := by
        decide
      exact hc α β γ _ _ _ _ _

/-- **`3 ^ j` steps of a linear rule over `ZMod 3`, in one identity**: the Frobenius identity in
characteristic three, `(α X⁻¹ + β + γ X) ^ 3 = α X⁻³ + β + γ X ^ 3` over `ZMod 3`, read on the
iterate. Three applications of the induction hypothesis put the iterate at `i` over the seven cells
`i + k * 3 ^ j` for `k` from `-3` to `3`; the coefficients at `k = ±1` and `k = ±2` are multiples of
`3`, those at `k = -3`, `0` and `3` are `α ^ 3`, `β ^ 3 + 6 α β γ` and `γ ^ 3`, and `a ^ 3 = a`
over `ZMod 3`. The collapse is checked on all `3 ^ 10` values of the ten variables. The case of
characteristic two is `iterate_two_pow_step_linear`. -/
theorem iterate_three_pow_step_linear (α β γ : ZMod 3) :
    ∀ (j : ℕ) (x : ℤ → ZMod 3) (i : ℤ),
      ((step fun a b c => α * a + β * b + γ * c) ^[3 ^ j] x) i =
        α * x (i - 3 ^ j) + β * x i + γ * x (i + 3 ^ j) := by
  intro j
  induction j with
  | zero =>
      intro x i
      change step (fun a b c => α * a + β * b + γ * c) x i =
        α * x (i - (3 : ℤ) ^ (0 : ℕ)) + β * x i + γ * x (i + (3 : ℤ) ^ (0 : ℕ))
      norm_num [step]
  | succ j ih =>
      intro x i
      have hiter : (3 : ℕ) ^ (j + 1) = 3 ^ j + 3 ^ j + 3 ^ j := by rw [pow_succ]; ring
      have hpow : (3 : ℤ) ^ (j + 1) = (3 : ℤ) ^ j + (3 : ℤ) ^ j + (3 : ℤ) ^ j := by
        rw [pow_succ]; ring
      rw [hiter, Function.iterate_add_apply, Function.iterate_add_apply]
      simp only [ih]
      have e1 : i - (3 : ℤ) ^ j - (3 : ℤ) ^ j - (3 : ℤ) ^ j = i - (3 : ℤ) ^ (j + 1) := by
        rw [hpow]; ring
      have e2 : i + (3 : ℤ) ^ j + (3 : ℤ) ^ j + (3 : ℤ) ^ j = i + (3 : ℤ) ^ (j + 1) := by
        rw [hpow]; ring
      have hc : ∀ α β γ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ZMod 3,
          α * (α * (α * x₁ + β * x₂ + γ * x₃) + β * (α * x₂ + β * x₃ + γ * x₄) +
              γ * (α * x₃ + β * x₄ + γ * x₅)) +
            β * (α * (α * x₂ + β * x₃ + γ * x₄) + β * (α * x₃ + β * x₄ + γ * x₅) +
              γ * (α * x₄ + β * x₅ + γ * x₆)) +
            γ * (α * (α * x₃ + β * x₄ + γ * x₅) + β * (α * x₄ + β * x₅ + γ * x₆) +
              γ * (α * x₅ + β * x₆ + γ * x₇)) =
          α * x₁ + β * x₄ + γ * x₇ := by
        decide +kernel
      simp only [sub_add_cancel, add_sub_cancel_right, e1, e2]
      exact hc α β γ _ _ _ _ _ _ _

/-! ## Quiescent rules: the light cone -/

/-- **The support bound propagates forward, above**: under a quiescent rule, if `x` vanishes past
`M`, every iterate at stage `t` vanishes past `M + t`. -/
theorem iterate_step_eq_zero_of_gt [Zero Q] (f : Q → Q → Q → Q) (hq : f 0 0 0 = 0) (x : ℤ → Q)
    {M : ℤ} (hM : ∀ k : ℤ, M < k → x k = 0) :
    ∀ (t : ℕ) (j : ℤ), M + (t : ℤ) < j → ((step f)^[t] x) j = 0 := by
  intro t
  induction t with
  | zero => intro j hj; exact hM j (by simpa using hj)
  | succ t ih =>
      intro j hj
      rw [Function.iterate_succ_apply']
      change f (((step f)^[t] x) (j - 1)) (((step f)^[t] x) j) (((step f)^[t] x) (j + 1)) = 0
      rw [ih (j - 1) (by push_cast at hj; omega), ih j (by push_cast at hj; omega),
        ih (j + 1) (by push_cast at hj; omega)]
      exact hq

/-- **The support bound propagates forward, below**, the mirror. -/
theorem iterate_step_eq_zero_of_lt [Zero Q] (f : Q → Q → Q → Q) (hq : f 0 0 0 = 0) (x : ℤ → Q)
    {M : ℤ} (hM : ∀ k : ℤ, k < M → x k = 0) :
    ∀ (t : ℕ) (j : ℤ), j < M - (t : ℤ) → ((step f)^[t] x) j = 0 := by
  intro t
  induction t with
  | zero => intro j hj; exact hM j (by simpa using hj)
  | succ t ih =>
      intro j hj
      rw [Function.iterate_succ_apply']
      change f (((step f)^[t] x) (j - 1)) (((step f)^[t] x) j) (((step f)^[t] x) (j + 1)) = 0
      rw [ih (j - 1) (by push_cast at hj; omega), ih j (by push_cast at hj; omega),
        ih (j + 1) (by push_cast at hj; omega)]
      exact hq

/-! ## Rule `90`: the column at cell `1` from the single seed -/

/-- **The light cone's edge is live**: the leftmost reachable cell at stage `r`, from the single
seed `Pi.single 0 1` under rule `90`, always carries a `1`. -/
private theorem step90_single_edge :
    ∀ r : ℕ,
      ((step rule90) ^[r] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) (-(r : ℤ)) = 1 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      have hM : ∀ k : ℤ, k < 0 → (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) k = 0 := by
        intro k hk
        exact Pi.single_eq_of_ne (by omega) _
      have hq : rule90 0 0 0 = 0 := by decide
      have hleft2 := iterate_step_eq_zero_of_lt rule90 hq
        (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) hM r (-(r : ℤ) - 2) (by omega)
      change ((step rule90) ^[r + 1] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2))
        (-((r : ℤ) + 1)) = 1
      have e1 : -((r : ℤ) + 1) - 1 = -(r : ℤ) - 2 := by ring
      have e2 : -((r : ℤ) + 1) + 1 = -(r : ℤ) := by ring
      rw [Function.iterate_succ_apply']
      simp only [step, rule90]
      rw [e1, e2, hleft2, ih]
      decide

/-- The doubling identity read at cell `1` from the single seed. -/
private theorem step90_single_step (j r : ℕ) :
    ((step rule90) ^[2 ^ j + r] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) 1
      = ((step rule90) ^[r] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) (1 - 2 ^ j)
        + ((step rule90) ^[r] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) (1 + 2 ^ j) := by
  rw [Function.iterate_add_apply, iterate_two_pow_step90]

/-- **Live at `2 ^ (j + 1) - 1`**: from the single seed, the
column of rule `90` at cell `1` reads `1` at every stage `2 ^ j' - 1` with `j' ≥ 1`. Route:
`2 ^ (j + 1) - 1 = 2 ^ j + (2 ^ j - 1)`, and the doubling identity at `r = 2 ^ j - 1` gives the
live edge cell plus a cell beyond the `r`-step support. -/
theorem column_step90_single_one_live (j : ℕ) :
    ((step rule90) ^[2 ^ (j + 1) - 1] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) 1 = 1 := by
  have h1 : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
  have hidx : 2 ^ j + (2 ^ j - 1) = 2 ^ (j + 1) - 1 := by rw [pow_succ]; omega
  have hstep := step90_single_step j (2 ^ j - 1)
  rw [hidx] at hstep
  have hcast : ((2 ^ j - 1 : ℕ) : ℤ) = (2 : ℤ) ^ j - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have hEdge := step90_single_edge (2 ^ j - 1)
  have heq : -((2 ^ j - 1 : ℕ) : ℤ) = 1 - (2 : ℤ) ^ j := by rw [hcast]; ring
  rw [heq] at hEdge
  have hM0 : ∀ k : ℤ, 0 < k → (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) k = 0 := by
    intro k hk; exact Pi.single_eq_of_ne (by omega) _
  have hq : rule90 0 0 0 = 0 := by decide
  have hZero := iterate_step_eq_zero_of_gt rule90 hq
    (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) hM0 (2 ^ j - 1) (1 + (2 : ℤ) ^ j) (by omega)
  rw [hstep, hEdge, hZero]
  decide

/-- **Dead strictly between two live stages**: at `2 ^ j + r`
with `r < 2 ^ j - 1`, the column of rule `90` at cell `1` from the single seed reads `0`. Both
summands of the doubling identity land beyond the `r`-step support, above (`1 + 2 ^ j`) and below
(`1 - 2 ^ j`, exactly where `r < 2 ^ j - 1` bites). -/
theorem column_step90_single_one_dead_between (j r : ℕ) (hr : r < 2 ^ j - 1) :
    ((step rule90) ^[2 ^ j + r] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) 1 = 0 := by
  have hcastp : ((2 ^ j : ℕ) : ℤ) = (2 : ℤ) ^ j := by push_cast; ring
  have hstep := step90_single_step j r
  have hM0 : ∀ k : ℤ, 0 < k → (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) k = 0 := by
    intro k hk; exact Pi.single_eq_of_ne (by omega) _
  have hMlt : ∀ k : ℤ, k < 0 → (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) k = 0 := by
    intro k hk; exact Pi.single_eq_of_ne (by omega) _
  have hq : rule90 0 0 0 = 0 := by decide
  have hZ1 := iterate_step_eq_zero_of_lt rule90 hq
    (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) hMlt r (1 - (2 : ℤ) ^ j) (by omega)
  have hZ2 := iterate_step_eq_zero_of_gt rule90 hq
    (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) hM0 r (1 + (2 : ℤ) ^ j) (by omega)
  rw [hstep, hZ1, hZ2]
  decide

/-- **The column of rule `90` at cell `1` is not eventually periodic**, from the single seed
`Pi.single 0 1`. Given a period `P` from `N`, pick `j` past `N + P + 1`; stage `2 ^ j - 1` is live
and stage `2 ^ j - 1 + P` is dead, contradicting the period. -/
theorem not_eventuallyPeriodic_column_step90_single_one :
    ¬ DrivenColumns.EventuallyPeriodic
      (column rule90 (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 1) := by
  rintro ⟨P, N, hP, hper⟩
  set j : ℕ := N + P + 2 with hj_def
  have hjbig : N + P + 1 < 2 ^ j := by
    have hlt := Nat.lt_two_pow_self (n := j)
    omega
  have hj1 : 1 ≤ j := by omega
  have hlive := column_step90_single_one_live (j - 1)
  rw [show j - 1 + 1 = j from by omega] at hlive
  have ht1N : N ≤ 2 ^ j - 1 := by omega
  have hr : P - 1 < 2 ^ j - 1 := by omega
  have hdb := column_step90_single_one_dead_between j (P - 1) hr
  have hidx : 2 ^ j + (P - 1) = 2 ^ j - 1 + P := by omega
  rw [hidx] at hdb
  have hthis := hper (2 ^ j - 1) ht1N
  simp only [column] at hthis
  rw [hdb, hlive] at hthis
  exact absurd hthis (by decide)

/-- The joint-satisfiability witness for `eventuallyPeriodic_column_unique_of_left_injective`'s
seven hypotheses: rule `90` over `ZMod 2` with `q = 0`, from the single seed `Pi.single 0 1`,
`m = 0` and `i = j = 0`; the column at the seed's own cell reads `1` at stage `0` and `0` ever
after. -/
theorem eventuallyPeriodic_column_unique_of_left_injective_nonvacuous :
    rule90 0 0 0 = 0 ∧ (∀ b c : ZMod 2, Function.Injective fun a => rule90 a b c) ∧
      (∀ c : ZMod 2, c ≠ 0 → rule90 0 0 c ≠ 0) ∧
      (∀ i : ℤ, i < 0 → (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) i = 0) ∧
      (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 0 ≠ 0 ∧
      DrivenColumns.EventuallyPeriodic
        (column rule90 (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 0) ∧
      DrivenColumns.EventuallyPeriodic
        (column rule90 (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2) 0) := by
  -- the orbit of the single seed is mirror symmetric
  have hsym : ∀ t : ℕ, ∀ k : ℤ,
      ((step rule90)^[t] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) (-k)
        = ((step rule90)^[t] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) k := by
    intro t
    induction t with
    | zero =>
        intro k
        simp only [Function.iterate_zero, id_eq, Pi.single_apply, neg_eq_zero]
    | succ t ih =>
        intro k
        rw [Function.iterate_succ_apply']
        simp only [step, rule90]
        rw [show -k - 1 = -(k + 1) from by ring, show -k + 1 = -(k - 1) from by ring, ih (k + 1),
          ih (k - 1), add_comm]
  have hzero : ∀ t : ℕ, 1 ≤ t →
      ((step rule90)^[t] (Pi.single (0 : ℤ) (1 : ZMod 2) : ℤ → ZMod 2)) 0 = 0 := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    simp only [step, rule90, zero_sub, zero_add]
    rw [hsym u 1]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  refine ⟨by decide, fun b c a a' h => ?_, fun c hc h => hc ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · simpa [rule90] using h
  · simpa [rule90] using h
  · exact Pi.single_eq_of_ne (by omega) _
  · rw [Pi.single_eq_same]; decide
  · exact ⟨1, 1, one_pos, fun u hu => by
      simp only [column, hzero u hu, hzero (u + 1) (by omega)]⟩
  · exact ⟨1, 1, one_pos, fun u hu => by
      simp only [column, hzero u hu, hzero (u + 1) (by omega)]⟩

end LocalRuleColumns
