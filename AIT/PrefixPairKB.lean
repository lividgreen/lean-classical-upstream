module

public import Mathlib.Computability.RE
public import AIT.PrefixInvarianceKB

/-!
# `KB`'s subadditivity on pairs

The pairing half of the universal-machine description, over the prefix
complexity `KB` of `AIT/PrefixMachine.lean` and the universal prefix machine `univPrefix` of
`AIT/PrefixInvarianceKB.lean`.

## What this establishes

* `KB_pair_le` — **`KB`'s subadditivity on pairs**: `∃ c, ∀ x y, KB (Nat.pair x y) ≤ KB x + KB y +
  c`. A single new machine searches its own input for the ONE point at which it splits into a
  description for `x` followed by a description for `y`, each read through `univPrefix`: since
  `univPrefix`'s own halting domain is prefix-free (`prefixFree_univPrefix_dom`), an input has at
  most one such split, so no serialization parser and no per-machine dovetail are needed — the
  search runs on `Nat.Partrec.Code.evaln` directly, over `univPrefix` alone.
* `exists_pair_desc` — the description of a pair that proof reads: a bit-string of length
  `KB x + KB y` on which `pairMachine` outputs `Nat.pair x y`.
* `exists_seqMachine` — **the split-point search for a description followed by a tail**: for a
  code `a` with a prefix-free halting domain and a partial recursive tail `f v n` whose domains in
  `n` are prefix-free for each `v`, a code whose own domain is prefix-free and which, on `u ++ r`
  with `a` outputting `v` on `u`, outputs `f v` on `r`.
* `KB_chain_index_le` — **the easy direction of the chain rule with an index field of known
  length**: for a partial recursive `g` of a triple and a computable `L`, every value of
  `g x y i` with `i < 2 ^ L x y` has `KB z ≤ KB x + KB y + L x y + c`, with `c` fixed before
  `x`, `y` and `i`; the index is read as exactly `L x y` raw bits, one bit each.
* `KB_le_size_add_KB_size` — **the easy half of `K(x) ≤ |x| + K(|x|) + O(1)`** (Li–Vitányi): `∃ c,
  ∀ n, KB n ≤ Nat.size n + KB (Nat.size n) + c`, a description of the bit-length followed by
  exactly `Nat.size n` raw bits locating `n` among the numbers of that length.

## What this does NOT establish (flagged)

* This is **not** the same fact as `AdditiveComplexity.KE_subadditive` in another currency:
  `KE_subadditive` composes `Code.pair`, running both programs on the SAME input, definitionally;
  here the two descriptions carry different arguments, no such combinator reaches across them, and
  the split-point search is the whole content.
* The constant is `elen` of a `Classical.choose`n machine: existential, uncomputed.
-/


@[expose] public section

namespace PrefixMachine

open Nat.Partrec Nat.Partrec.Code AdditiveComplexity CodeEvalLaws

/-! ## The split-point search, primitive-recursively -/

private theorem primrec_split_k : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).1 :=
  (Primrec.fst.comp Primrec.unpair).comp Primrec.snd

private theorem primrec_split_s : Primrec fun p : ℕ × ℕ => (Nat.unpair p.2).2 :=
  (Primrec.snd.comp Primrec.unpair).comp Primrec.snd

private theorem primrec_split_w : Primrec fun p : ℕ × ℕ => natToBits p.1 :=
  primrec_natToBits.comp Primrec.fst

private theorem primrec_split_take : Primrec fun p : ℕ × ℕ =>
    (natToBits p.1).take (Nat.unpair p.2).1 :=
  Primrec.comp Primrec.list_take (primrec_split_k.pair primrec_split_w)

private theorem primrec_split_drop : Primrec fun p : ℕ × ℕ =>
    (natToBits p.1).drop (Nat.unpair p.2).1 :=
  Primrec.comp Primrec.list_drop (primrec_split_k.pair primrec_split_w)

private theorem primrec_split_arg_a : Primrec fun p : ℕ × ℕ =>
    bitsToNat ((natToBits p.1).take (Nat.unpair p.2).1) :=
  primrec_bitsToNat.comp primrec_split_take

private theorem primrec_split_arg_b : Primrec fun p : ℕ × ℕ =>
    bitsToNat ((natToBits p.1).drop (Nat.unpair p.2).1) :=
  primrec_bitsToNat.comp primrec_split_drop

/-- **The split-point search predicate**, primitive-recursively: writing `n = Nat.pair k s`, does
`univPrefix` halt by stage `s` on the first `k` bits of `m`'s bit-string. -/
private theorem primrec₂_split_cond : Primrec₂ fun (m n : ℕ) =>
    (evaln (Nat.unpair n).2 univPrefix
      (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome := by
  have hq : Primrec fun p : ℕ × ℕ => (((Nat.unpair p.2).2, univPrefix),
      bitsToNat ((natToBits p.1).take (Nat.unpair p.2).1)) :=
    (primrec_split_s.pair (Primrec.const univPrefix)).pair primrec_split_arg_a
  have hev : Primrec fun p : ℕ × ℕ =>
      evaln (Nat.unpair p.2).2 univPrefix
        (bitsToNat ((natToBits p.1).take (Nat.unpair p.2).1)) :=
    (Nat.Partrec.Code.primrec_evaln.comp hq).of_eq fun p => rfl
  exact Primrec.option_isSome.comp hev

/-! ## The split-point search, as a value: `Nat.rfind` reduces to `Nat.find` -/

open scoped Classical in
/-- Once the state has bottomed out, `Nat.rfind` over the split predicate reproduces `Nat.find` —
the same reduction `BitStringPrimrec.rfind_acceptedList_eq` makes for `pfy`'s own search. -/
private theorem rfind_split_cond_eq (m : ℕ) :
    Nat.rfind (fun n : ℕ => Part.some
        ((evaln (Nat.unpair n).2 univPrefix
          (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome)) =
      if h : ∃ n : ℕ, (evaln (Nat.unpair n).2 univPrefix
          (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome = true then
        Part.some (Nat.find h) else Part.none := by
  split
  · rename_i h
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨by simp [Nat.find_spec h], fun {j} hj => ?_⟩
    simp only [Part.mem_some_iff]
    exact (Bool.eq_false_iff.mpr (fun hc => Nat.find_min h hj hc)).symm
  · rename_i h
    apply Part.eq_none_iff.mpr
    rintro n hn
    replace hn := Nat.mem_rfind.mp hn
    exact h ⟨n, by simpa using hn.1⟩

/-! ## The machine, as a code -/

theorem partrec_pairMachine_fn :
    Nat.Partrec (fun m : ℕ =>
      (Nat.rfind fun n : ℕ => Part.some
          ((evaln (Nat.unpair n).2 univPrefix
            (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome)).bind
        fun n : ℕ =>
          (univPrefix.eval (bitsToNat ((natToBits m).take (Nat.unpair n).1))).bind
            fun x : ℕ =>
              (univPrefix.eval (bitsToNat ((natToBits m).drop (Nat.unpair n).1))).bind
                fun y : ℕ => Part.some (Nat.pair x y)) := by
  have hArfind : Partrec fun m : ℕ => Nat.rfind fun n : ℕ => Part.some
      ((evaln (Nat.unpair n).2 univPrefix
        (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome) :=
    Partrec.rfind primrec₂_split_cond.to_comp.partrec₂
  have hEvalA_raw : Partrec fun mn : ℕ × ℕ =>
      univPrefix.eval (bitsToNat ((natToBits mn.1).take (Nat.unpair mn.2).1)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const univPrefix) primrec_split_arg_a.to_comp
  have hEvalB_raw : Partrec fun mn : ℕ × ℕ =>
      univPrefix.eval (bitsToNat ((natToBits mn.1).drop (Nat.unpair mn.2).1)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const univPrefix) primrec_split_arg_b.to_comp
  have hx2 : Primrec₂ fun (a : (ℕ × ℕ) × ℕ) (_ : ℕ) => a.2 :=
    Primrec.comp₂ Primrec.snd Primrec₂.left
  have hpairxy : Primrec₂ fun (a : (ℕ × ℕ) × ℕ) (y : ℕ) => Nat.pair a.2 y :=
    Primrec₂.natPair.comp₂ hx2 Primrec₂.right
  have hLevel2 : Partrec fun a : (ℕ × ℕ) × ℕ =>
      (univPrefix.eval (bitsToNat ((natToBits a.1.1).drop (Nat.unpair a.1.2).1))).bind
        fun y => Part.some (Nat.pair a.2 y) :=
    Partrec.bind (hEvalB_raw.comp Computable.fst) hpairxy.to_comp.partrec₂
  have hLevel1 : Partrec fun mn : ℕ × ℕ =>
      (univPrefix.eval (bitsToNat ((natToBits mn.1).take (Nat.unpair mn.2).1))).bind
        fun x => (univPrefix.eval (bitsToNat ((natToBits mn.1).drop (Nat.unpair mn.2).1))).bind
          fun y => Part.some (Nat.pair x y) :=
    Partrec.bind hEvalA_raw hLevel2
  exact Partrec.nat_iff.mp (Partrec.bind hArfind hLevel1)

/-- **The pairing machine, as a code.** Searches its input, read as bits, for the one point where
it splits into a description for one value followed by a description for another, each read
through `univPrefix`. -/
noncomputable def pairMachine : Code :=
  Classical.choose (exists_code.mp partrec_pairMachine_fn)

theorem pairMachine_eval : pairMachine.eval =
    fun m : ℕ =>
      (Nat.rfind fun n : ℕ => Part.some
          ((evaln (Nat.unpair n).2 univPrefix
            (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome)).bind
        fun n : ℕ =>
          (univPrefix.eval (bitsToNat ((natToBits m).take (Nat.unpair n).1))).bind
            fun x : ℕ =>
              (univPrefix.eval (bitsToNat ((natToBits m).drop (Nat.unpair n).1))).bind
                fun y : ℕ => Part.some (Nat.pair x y) :=
  Classical.choose_spec (exists_code.mp partrec_pairMachine_fn)

/-! ## The machine's own halting domain, read as bit-strings, is prefix-free -/

/-- Two members of a prefix-free set that prefix a common list coincide, and so do the remainders
— the peeling step of the machine's decode, proved locally in two lines. -/
private theorem peel {S : Set (List Bool)} (h : PrefixFree S)
    {w w' r1 r2 : List Bool} (hw : w ∈ S) (hw' : w' ∈ S) (heq : w ++ r1 = w' ++ r2) :
    w = w' ∧ r1 = r2 := by
  have hww' : w = w' := by
    rcases le_total w.length w'.length with hle | hle
    · have hp : w <+: w' ++ r2 := ⟨r1, heq⟩
      exact h w hw w' hw' ((List.isPrefix_append_of_length hle).mp hp)
    · have hp : w' <+: w ++ r1 := ⟨r2, heq.symm⟩
      exact (h w' hw' w hw ((List.isPrefix_append_of_length hle).mp hp)).symm
  refine ⟨hww', ?_⟩
  rw [hww'] at heq
  exact List.append_cancel_left heq

/-- Any input `pairMachine` halts on decomposes, through the split-point search, into two halves
each genuinely in `univPrefix`'s own halting domain (read as bit-strings). -/
private theorem pairMachine_decomp {m : ℕ} (hm : m ∈ pairMachine.eval.Dom) :
    ∃ n : ℕ,
      natToBits m = (natToBits m).take (Nat.unpair n).1 ++ (natToBits m).drop (Nat.unpair n).1 ∧
      (natToBits m).take (Nat.unpair n).1 ∈ natToBits '' univPrefix.eval.Dom ∧
      (natToBits m).drop (Nat.unpair n).1 ∈ natToBits '' univPrefix.eval.Dom := by
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hm
  rw [congrFun pairMachine_eval m] at hv
  obtain ⟨n, hn, hbv⟩ := Part.mem_bind_iff.mp hv
  have hnfind : true = (evaln (Nat.unpair n).2 univPrefix
      (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome :=
    Part.mem_some_iff.mp (Nat.rfind_spec hn)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hnfind.symm
  have huD : (natToBits m).take (Nat.unpair n).1 ∈ natToBits '' univPrefix.eval.Dom :=
    ⟨bitsToNat ((natToBits m).take (Nat.unpair n).1),
      Part.dom_iff_mem.mpr ⟨u, evaln_sound hu⟩, natToBits_bitsToNat _⟩
  obtain ⟨x, hx, hbv2⟩ := Part.mem_bind_iff.mp hbv
  obtain ⟨y, hy, -⟩ := Part.mem_bind_iff.mp hbv2
  have hvD : (natToBits m).drop (Nat.unpair n).1 ∈ natToBits '' univPrefix.eval.Dom :=
    ⟨bitsToNat ((natToBits m).drop (Nat.unpair n).1),
      Part.dom_iff_mem.mpr ⟨y, hy⟩, natToBits_bitsToNat _⟩
  exact ⟨n, (List.take_append_drop (Nat.unpair n).1 (natToBits m)).symm, huD, hvD⟩

/-- **`pairMachine`'s own halting domain, read as bit-strings, is prefix-free.** Two accepted
inputs decompose (`pairMachine_decomp`) into two halves each in `univPrefix`'s own domain; a
prefix relation between the whole inputs peels (`peel`, over `univPrefix`'s domain, prefix-free by
`prefixFree_univPrefix_dom`) to a matching first half and then — read again through
`prefixFree_univPrefix_dom` — a matching second half. -/
theorem prefixFree_pairMachine_dom : PrefixFree (natToBits '' pairMachine.eval.Dom) := by
  intro p₁ hp₁ p₂ hp₂ hpre
  obtain ⟨m₁, hm₁, rfl⟩ := hp₁
  obtain ⟨m₂, hm₂, rfl⟩ := hp₂
  obtain ⟨n₁, heq₁, hu₁, hv₁⟩ := pairMachine_decomp hm₁
  obtain ⟨n₂, heq₂, hu₂, hv₂⟩ := pairMachine_decomp hm₂
  rw [heq₁, heq₂] at hpre ⊢
  obtain ⟨r, hr⟩ := hpre
  rw [List.append_assoc] at hr
  obtain ⟨htake_eq, hdrop_eq⟩ := peel prefixFree_univPrefix_dom hu₁ hu₂ hr
  have hdrop_pre :
      (natToBits m₁).drop (Nat.unpair n₁).1 <+: (natToBits m₂).drop (Nat.unpair n₂).1 :=
    ⟨r, hdrop_eq⟩
  have hdrop_eq' :
      (natToBits m₁).drop (Nat.unpair n₁).1 = (natToBits m₂).drop (Nat.unpair n₂).1 :=
    prefixFree_univPrefix_dom _ hv₁ _ hv₂ hdrop_pre
  rw [htake_eq, hdrop_eq']

/-! ## `KB`'s subadditivity on pairs -/

/-- **A shortest pair description.** Take the `KB`-optimal descriptions `(d₁, q₁)` for `x` and
`(d₂, q₂)` for `y`; each converges through `univPrefix` (`univPrefix_spec`), and `E d₂` is never
empty (`E_ne_nil`), so the concatenation's own split point `(E d₁ ++ q₁).length` is strictly below
its length. The split-point search finds SOME point satisfying the predicate — `Nat.find`'s own
witness — and since `univPrefix`'s domain is prefix-free, that point coincides with the genuine
split (both are `.take`-prefixes of the same list, comparable, hence equal, hence equal-length by
`min`), so both `univPrefix.eval` calls resolve exactly as intended and `pairMachine` outputs
`Nat.pair x y` on the concatenated description, of length `KB x + KB y`. -/
theorem exists_pair_desc (x y : ℕ) :
    ∃ w : List Bool, w.length = KB x + KB y ∧
      pairMachine.eval (bitsToNat w) = Part.some (Nat.pair x y) := by
  obtain ⟨d₁, q₁, hxmem, hxlen⟩ := exists_min_KB x
  obtain ⟨d₂, q₂, hymem, hylen⟩ := exists_min_KB y
  have hux : univPrefix.eval (bitsToNat (E d₁ ++ q₁)) = Part.some x := by
    rw [univPrefix_spec]; exact Part.eq_some_iff.mpr hxmem
  have huy : univPrefix.eval (bitsToNat (E d₂ ++ q₂)) = Part.some y := by
    rw [univPrefix_spec]; exact Part.eq_some_iff.mpr hymem
  have hu1D : (E d₁ ++ q₁) ∈ natToBits '' univPrefix.eval.Dom :=
    ⟨bitsToNat (E d₁ ++ q₁), Part.dom_iff_mem.mpr ⟨x, Part.eq_some_iff.mp hux⟩,
      natToBits_bitsToNat _⟩
  set w : List Bool := (E d₁ ++ q₁) ++ (E d₂ ++ q₂) with hwdef
  have hklt : (E d₁ ++ q₁).length < w.length := by
    have hpos : 0 < (E d₂).length := List.length_pos_iff.mpr (E_ne_nil d₂)
    simp only [hwdef, List.length_append]
    omega
  have htakek : w.take (E d₁ ++ q₁).length = E d₁ ++ q₁ := List.take_left
  have hdropk : w.drop (E d₁ ++ q₁).length = E d₂ ++ q₂ := List.drop_left
  have hu1D' : w.take (E d₁ ++ q₁).length ∈ natToBits '' univPrefix.eval.Dom := by
    rw [htakek]; exact hu1D
  -- The search converges: `(E d₁ ++ q₁).length` paired with a runtime bound for `x` satisfies it.
  obtain ⟨s, hs⟩ := evaln_complete.mp (Part.eq_some_iff.mp hux)
  have hwitness : (evaln (Nat.unpair (Nat.pair (E d₁ ++ q₁).length s)).2 univPrefix
      (bitsToNat ((natToBits (bitsToNat w)).take
        (Nat.unpair (Nat.pair (E d₁ ++ q₁).length s)).1))).isSome = true := by
    rw [Nat.unpair_pair, natToBits_bitsToNat, htakek]
    exact Option.isSome_iff_exists.mpr ⟨x, hs⟩
  have hex : ∃ n : ℕ, (evaln (Nat.unpair n).2 univPrefix
      (bitsToNat ((natToBits (bitsToNat w)).take (Nat.unpair n).1))).isSome = true :=
    ⟨_, hwitness⟩
  set n : ℕ := Nat.find hex with hndef
  have hnspec := Nat.find_spec hex
  rw [← hndef] at hnspec
  -- The found split coincides with the genuine one, by `univPrefix`'s prefix-freeness.
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hnspec
  have hnD : (natToBits (bitsToNat w)).take (Nat.unpair n).1 ∈ natToBits '' univPrefix.eval.Dom :=
    ⟨bitsToNat ((natToBits (bitsToNat w)).take (Nat.unpair n).1),
      Part.dom_iff_mem.mpr ⟨v, evaln_sound hv⟩, natToBits_bitsToNat _⟩
  rw [natToBits_bitsToNat] at hnD
  have hcomp : w.take (Nat.unpair n).1 <+: w.take (E d₁ ++ q₁).length ∨
      w.take (E d₁ ++ q₁).length <+: w.take (Nat.unpair n).1 :=
    (le_total (Nat.unpair n).1 (E d₁ ++ q₁).length).imp
      (fun h => List.take_prefix_take_left h) (fun h => List.take_prefix_take_left h)
  have htakeeq : w.take (Nat.unpair n).1 = w.take (E d₁ ++ q₁).length := by
    rcases hcomp with h | h
    · exact prefixFree_univPrefix_dom _ hnD _ hu1D' h
    · exact (prefixFree_univPrefix_dom _ hu1D' _ hnD h).symm
  have hklen : (Nat.unpair n).1 = (E d₁ ++ q₁).length := by
    have := congrArg List.length htakeeq
    simp only [List.length_take] at this
    omega
  -- Both halves now resolve exactly as intended.
  have hfinal : pairMachine.eval (bitsToNat w) = Part.some (Nat.pair x y) := by
    rw [congrFun pairMachine_eval (bitsToNat w), rfind_split_cond_eq, dite_eq_left hex, ← hndef,
      Part.bind_some, natToBits_bitsToNat, hklen, htakek, hux, Part.bind_some, hdropk, huy,
      Part.bind_some]
  have hxlen' : (E d₁).length + q₁.length = KB x := hxlen
  have hylen' : (E d₂).length + q₂.length = KB y := hylen
  have hwlen : w.length = (E d₁).length + q₁.length + ((E d₂).length + q₂.length) := by
    simp only [hwdef, List.length_append]
  exact ⟨w, by omega, hfinal⟩

/-- **`KB`'s subadditivity on pairs.** The pair description of `exists_pair_desc` is read by
`pairMachine`, whose halting domain is prefix-free (`prefixFree_pairMachine_dom`), so `pfy`
reproduces its `eval` exactly and `KB_le` applies at the machine's own length. -/
theorem KB_pair_le : ∃ c, ∀ x y, KB (Nat.pair x y) ≤ KB x + KB y + c := by
  refine ⟨elen pairMachine, fun x y => ?_⟩
  obtain ⟨w, hwlen, hfinal⟩ := exists_pair_desc x y
  have hpf : PrefixFree (natToBits '' pairMachine.eval.Dom) := prefixFree_pairMachine_dom
  have hpfy_eq : pfy pairMachine = pairMachine.eval := pfy_eq_of_prefixFree _ hpf
  have hmem : Nat.pair x y ∈ pfy pairMachine (bitsToNat w) := by
    rw [hpfy_eq, hfinal]; exact Part.mem_some _
  have hKBle : KB (Nat.pair x y) ≤ elen pairMachine + w.length := KB_le hmem
  omega

/-! ## A machine that reads one self-delimiting description and then a tail

For a code `a` with a prefix-free halting domain and a partial recursive tail `f` whose own domains
are prefix-free, the machine that searches for the point at which its input splits into a word `a`
halts on, followed by a word `f` halts on at `a`'s value, has a prefix-free domain and computes `f`
at `a`'s value. `pairMachine` is the case where the tail is another run of `univPrefix`. -/

private theorem primrec₂_seq_cond (a : Code) : Primrec₂ fun (m n : ℕ) =>
    (evaln (Nat.unpair n).2 a
      (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome := by
  have hq : Primrec fun p : ℕ × ℕ => (((Nat.unpair p.2).2, a),
      bitsToNat ((natToBits p.1).take (Nat.unpair p.2).1)) :=
    (primrec_split_s.pair (Primrec.const a)).pair primrec_split_arg_a
  have hev : Primrec fun p : ℕ × ℕ =>
      evaln (Nat.unpair p.2).2 a
        (bitsToNat ((natToBits p.1).take (Nat.unpair p.2).1)) :=
    (Nat.Partrec.Code.primrec_evaln.comp hq).of_eq fun p => rfl
  exact Primrec.option_isSome.comp hev

open scoped Classical in
private theorem rfind_seq_cond_eq (a : Code) (m : ℕ) :
    Nat.rfind (fun n : ℕ => Part.some
        ((evaln (Nat.unpair n).2 a
          (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome)) =
      if h : ∃ n : ℕ, (evaln (Nat.unpair n).2 a
          (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome = true then
        Part.some (Nat.find h) else Part.none := by
  split
  · rename_i h
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    refine ⟨by simp [Nat.find_spec h], fun {j} hj => ?_⟩
    simp only [Part.mem_some_iff]
    exact (Bool.eq_false_iff.mpr (fun hc => Nat.find_min h hj hc)).symm
  · rename_i h
    apply Part.eq_none_iff.mpr
    rintro n hn
    replace hn := Nat.mem_rfind.mp hn
    exact h ⟨n, by simpa using hn.1⟩

private theorem partrec_seq_fn (a : Code) (f : ℕ → ℕ →. ℕ) (hf : Partrec₂ f) :
    Nat.Partrec (fun m : ℕ =>
      (Nat.rfind fun n : ℕ => Part.some
          ((evaln (Nat.unpair n).2 a
            (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome)).bind
        fun n : ℕ =>
          (a.eval (bitsToNat ((natToBits m).take (Nat.unpair n).1))).bind
            fun v : ℕ => f v (bitsToNat ((natToBits m).drop (Nat.unpair n).1))) := by
  have hArfind : Partrec fun m : ℕ => Nat.rfind fun n : ℕ => Part.some
      ((evaln (Nat.unpair n).2 a
        (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome) :=
    Partrec.rfind (primrec₂_seq_cond a).to_comp.partrec₂
  have hEvalA_raw : Partrec fun mn : ℕ × ℕ =>
      a.eval (bitsToNat ((natToBits mn.1).take (Nat.unpair mn.2).1)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const a) primrec_split_arg_a.to_comp
  have hdrop : Computable fun a' : (ℕ × ℕ) × ℕ =>
      bitsToNat ((natToBits a'.1.1).drop (Nat.unpair a'.1.2).1) :=
    primrec_split_arg_b.to_comp.comp Computable.fst
  have hLevel2 : Partrec fun a' : (ℕ × ℕ) × ℕ =>
      f a'.2 (bitsToNat ((natToBits a'.1.1).drop (Nat.unpair a'.1.2).1)) :=
    Partrec.comp hf (Computable.snd.pair hdrop)
  have hLevel1 : Partrec fun mn : ℕ × ℕ =>
      (a.eval (bitsToNat ((natToBits mn.1).take (Nat.unpair mn.2).1))).bind
        fun v => f v (bitsToNat ((natToBits mn.1).drop (Nat.unpair mn.2).1)) :=
    Partrec.bind hEvalA_raw hLevel2
  exact Partrec.nat_iff.mp (Partrec.bind hArfind hLevel1)

/-- **A machine that reads a description, then a tail.** For a code `a` whose halting domain is
prefix-free and a partial recursive `f v n` whose halting domain in `n`, read as bit-strings, is
prefix-free for each `v`, there is a code `M` with a prefix-free halting domain that, on an input
`u ++ r` with `a` outputting `v` on `u`, outputs `f v` on `r`: it searches its input for the one
point at which it splits into a word on which `a` halts and a remainder, which `f` then reads at
`a`'s value. The point is unique because `a`'s domain is prefix-free, and the domain of `M` is
prefix-free because `a`'s and each `f v`'s are. -/
theorem exists_seqMachine (a : Code) (ha : PrefixFree (natToBits '' a.eval.Dom))
    (f : ℕ → ℕ →. ℕ) (hf : Partrec₂ f)
    (hfpf : ∀ v, PrefixFree (natToBits '' (f v).Dom)) :
    ∃ M : Code, PrefixFree (natToBits '' M.eval.Dom) ∧
      ∀ (u r : List Bool) (v : ℕ), a.eval (bitsToNat u) = Part.some v →
        M.eval (bitsToNat (u ++ r)) = f v (bitsToNat r) := by
  obtain ⟨M, hM⟩ := exists_code.mp (partrec_seq_fn a f hf)
  have hdecomp : ∀ {m : ℕ}, m ∈ M.eval.Dom → ∃ (n v : ℕ),
      natToBits m = (natToBits m).take (Nat.unpair n).1 ++ (natToBits m).drop (Nat.unpair n).1 ∧
      (natToBits m).take (Nat.unpair n).1 ∈ natToBits '' a.eval.Dom ∧
      a.eval (bitsToNat ((natToBits m).take (Nat.unpair n).1)) = Part.some v ∧
      (natToBits m).drop (Nat.unpair n).1 ∈ natToBits '' (f v).Dom := by
    intro m hm
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hm
    rw [congrFun hM m] at hw
    obtain ⟨n, hn, hbv⟩ := Part.mem_bind_iff.mp hw
    have hnfind : true = (evaln (Nat.unpair n).2 a
        (bitsToNat ((natToBits m).take (Nat.unpair n).1))).isSome :=
      Part.mem_some_iff.mp (Nat.rfind_spec hn)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hnfind.symm
    obtain ⟨v, hv, hfv⟩ := Part.mem_bind_iff.mp hbv
    refine ⟨n, v, (List.take_append_drop (Nat.unpair n).1 (natToBits m)).symm, ?_,
      Part.eq_some_iff.mpr hv, ?_⟩
    · exact ⟨bitsToNat ((natToBits m).take (Nat.unpair n).1),
        Part.dom_iff_mem.mpr ⟨u, evaln_sound hu⟩, natToBits_bitsToNat _⟩
    · exact ⟨bitsToNat ((natToBits m).drop (Nat.unpair n).1),
        Part.dom_iff_mem.mpr ⟨w, hfv⟩, natToBits_bitsToNat _⟩
  refine ⟨M, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hpre
    obtain ⟨m₁, hm₁, rfl⟩ := hp₁
    obtain ⟨m₂, hm₂, rfl⟩ := hp₂
    obtain ⟨n₁, v₁, heq₁, hu₁, hv₁, hr₁⟩ := hdecomp hm₁
    obtain ⟨n₂, v₂, heq₂, hu₂, hv₂, hr₂⟩ := hdecomp hm₂
    rw [heq₁, heq₂] at hpre ⊢
    obtain ⟨r, hr⟩ := hpre
    rw [List.append_assoc] at hr
    obtain ⟨htake_eq, hdrop_eq⟩ := peel ha hu₁ hu₂ hr
    have hvv : v₁ = v₂ := by
      rw [htake_eq] at hv₁
      exact Part.some_inj.mp (hv₁.symm.trans hv₂)
    subst hvv
    have hdrop_pre :
        (natToBits m₁).drop (Nat.unpair n₁).1 <+: (natToBits m₂).drop (Nat.unpair n₂).1 :=
      ⟨r, hdrop_eq⟩
    have hdrop_eq' :
        (natToBits m₁).drop (Nat.unpair n₁).1 = (natToBits m₂).drop (Nat.unpair n₂).1 :=
      hfpf v₁ _ hr₁ _ hr₂ hdrop_pre
    rw [htake_eq, hdrop_eq']
  · intro u r v hav
    set w : List Bool := u ++ r with hwdef
    have hua : a.eval (bitsToNat u) = Part.some v := hav
    have huD : u ∈ natToBits '' a.eval.Dom :=
      ⟨bitsToNat u, Part.dom_iff_mem.mpr ⟨v, Part.eq_some_iff.mp hua⟩, natToBits_bitsToNat _⟩
    have htakek : w.take u.length = u := List.take_left
    have hdropk : w.drop u.length = r := List.drop_left
    have huD' : w.take u.length ∈ natToBits '' a.eval.Dom := by
      rw [htakek]; exact huD
    obtain ⟨s, hs⟩ := evaln_complete.mp (Part.eq_some_iff.mp hua)
    have hwitness : (evaln (Nat.unpair (Nat.pair u.length s)).2 a
        (bitsToNat ((natToBits (bitsToNat w)).take
          (Nat.unpair (Nat.pair u.length s)).1))).isSome = true := by
      rw [Nat.unpair_pair, natToBits_bitsToNat, htakek]
      exact Option.isSome_iff_exists.mpr ⟨v, hs⟩
    have hex : ∃ n : ℕ, (evaln (Nat.unpair n).2 a
        (bitsToNat ((natToBits (bitsToNat w)).take (Nat.unpair n).1))).isSome = true :=
      ⟨_, hwitness⟩
    set n : ℕ := Nat.find hex with hndef
    have hnspec := Nat.find_spec hex
    rw [← hndef] at hnspec
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hnspec
    have hnD : (natToBits (bitsToNat w)).take (Nat.unpair n).1 ∈ natToBits '' a.eval.Dom :=
      ⟨bitsToNat ((natToBits (bitsToNat w)).take (Nat.unpair n).1),
        Part.dom_iff_mem.mpr ⟨v', evaln_sound hv'⟩, natToBits_bitsToNat _⟩
    rw [natToBits_bitsToNat] at hnD
    have hcomp : w.take (Nat.unpair n).1 <+: w.take u.length ∨
        w.take u.length <+: w.take (Nat.unpair n).1 :=
      (le_total (Nat.unpair n).1 u.length).imp
        (fun h => List.take_prefix_take_left h) (fun h => List.take_prefix_take_left h)
    have htakeeq : w.take (Nat.unpair n).1 = w.take u.length := by
      rcases hcomp with h | h
      · exact ha _ hnD _ huD' h
      · exact (ha _ huD' _ hnD h).symm
    have hdropn : w.drop (Nat.unpair n).1 = r := by
      have hlen := congrArg List.length htakeeq
      simp only [List.length_take] at hlen
      have hlt : u.length ≤ w.length := by simp [hwdef]
      by_cases hk : (Nat.unpair n).1 ≤ u.length
      · have hklen : (Nat.unpair n).1 = u.length := by omega
        rw [hklen, hdropk]
      · have hwl : w.length = u.length := by omega
        have hr : r = [] := by
          have h2 : w.length = u.length + r.length := by simp [hwdef]
          exact List.length_eq_zero_iff.mp (by omega)
        rw [hr]
        exact List.drop_eq_nil_of_le (by omega)
    rw [congrFun hM (bitsToNat w), rfind_seq_cond_eq, dite_eq_left hex, ← hndef,
      Part.bind_some, natToBits_bitsToNat, htakeeq, htakek, hua, Part.bind_some, hdropn]

/-! ## The easy direction of the chain rule, for an index field of known length -/

/-- The tail of the chain machine: on `v = Nat.pair x y` and a remainder `n`, read as bits, accept
exactly the remainders of `L x y` bits and run `g` on `x`, `y` and the number those bits denote
(`natToBits n` has `L x y` bits exactly when `n + 1` lies in `[2 ^ L x y, 2 ^ (L x y + 1))`). -/
private def chainTail (g : ℕ → ℕ → ℕ → Part ℕ) (L : ℕ → ℕ → ℕ) (v : ℕ) : ℕ →. ℕ := fun n =>
  if (natToBits n).length = L (Nat.unpair v).1 (Nat.unpair v).2 then
    g (Nat.unpair v).1 (Nat.unpair v).2 (n + 1 - 2 ^ L (Nat.unpair v).1 (Nat.unpair v).2)
  else Part.none

private theorem partrec₂_chainTail {g : ℕ → ℕ → ℕ → Part ℕ} {L : ℕ → ℕ → ℕ}
    (hg : Partrec fun t : ℕ × ℕ × ℕ => g t.1 t.2.1 t.2.2) (hL : Computable₂ L) :
    Partrec₂ (chainTail g L) := by
  have hx : Computable fun p : ℕ × ℕ => (Nat.unpair p.1).1 :=
    (Computable.fst.comp Computable.unpair).comp Computable.fst
  have hy : Computable fun p : ℕ × ℕ => (Nat.unpair p.1).2 :=
    (Computable.snd.comp Computable.unpair).comp Computable.fst
  have hLxy : Computable fun p : ℕ × ℕ => L (Nat.unpair p.1).1 (Nat.unpair p.1).2 :=
    hL.comp hx hy
  have hlen : Computable fun p : ℕ × ℕ => (natToBits p.2).length :=
    Computable.list_length.comp (primrec_natToBits.to_comp.comp Computable.snd)
  have hc : Computable fun p : ℕ × ℕ =>
      decide ((natToBits p.2).length = L (Nat.unpair p.1).1 (Nat.unpair p.1).2) :=
    (Primrec.eq.decide.to_comp).comp hlen hLxy
  have hidx : Computable fun p : ℕ × ℕ =>
      p.2 + 1 - 2 ^ L (Nat.unpair p.1).1 (Nat.unpair p.1).2 := by
    have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    have h2 : Computable fun p : ℕ × ℕ => 2 ^ L (Nat.unpair p.1).1 (Nat.unpair p.1).2 :=
      hpow.to_comp.comp (Computable.const 2) hLxy
    exact Primrec.nat_sub.to_comp.comp
      (Primrec.succ.to_comp.comp Computable.snd) h2
  have hg' : Partrec fun p : ℕ × ℕ =>
      g (Nat.unpair p.1).1 (Nat.unpair p.1).2
        (p.2 + 1 - 2 ^ L (Nat.unpair p.1).1 (Nat.unpair p.1).2) :=
    Partrec.comp hg (hx.pair (hy.pair hidx))
  have := _root_.Partrec.cond hc hg' _root_.Partrec.none
  refine this.of_eq fun p => ?_
  by_cases h : (natToBits p.2).length = L (Nat.unpair p.1).1 (Nat.unpair p.1).2
  · simp [chainTail, h]
  · simp [chainTail, h]

private theorem prefixFree_chainTail (g : ℕ → ℕ → ℕ → Part ℕ) (L : ℕ → ℕ → ℕ) (v : ℕ) :
    PrefixFree (natToBits '' (chainTail g L v).Dom) := by
  intro p₁ hp₁ p₂ hp₂ hpre
  obtain ⟨n₁, hn₁, rfl⟩ := hp₁
  obtain ⟨n₂, hn₂, rfl⟩ := hp₂
  have hl₁ : (natToBits n₁).length = L (Nat.unpair v).1 (Nat.unpair v).2 := by
    by_contra h
    simp [chainTail, h] at hn₁
  have hl₂ : (natToBits n₂).length = L (Nat.unpair v).1 (Nat.unpair v).2 := by
    by_contra h
    simp [chainTail, h] at hn₂
  exact hpre.eq_of_length (hl₁.trans hl₂.symm)

/-- **The easy direction of the chain rule for prefix complexity, with an index field of known
length** (M. Li and P. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
§3.9): for a partial recursive `g` of a triple, given as a `Partrec` function of the triple, and a
computable field length `L`, one machine reads a description of `x`, then one of `y`, then exactly
`L x y` raw bits as the index `i`, and outputs the values of `g x y i`; every such value `z` has
`KB z ≤ KB x + KB y + L x y + c`, with `c` chosen before every `x`, `y` and `i`.
The index costs one bit per bit because the machine knows where it ends: its length `L x y` is
computed from the two descriptions already read, so the field needs no delimiter of its own, and
the machine's domain is prefix-free as the two descriptions' and the field's fixed length. -/
theorem KB_chain_index_le (g : ℕ → ℕ → ℕ → Part ℕ) (L : ℕ → ℕ → ℕ)
    (hg : Partrec fun t : ℕ × ℕ × ℕ => g t.1 t.2.1 t.2.2) (hL : Computable₂ L) :
    ∃ c, ∀ x y i, i < 2 ^ L x y → ∀ z ∈ g x y i, KB z ≤ KB x + KB y + L x y + c := by
  obtain ⟨M, hMpf, hM⟩ := exists_seqMachine pairMachine prefixFree_pairMachine_dom
    (chainTail g L) (partrec₂_chainTail hg hL) (prefixFree_chainTail g L)
  refine ⟨elen M, fun x y i hi z hz => ?_⟩
  obtain ⟨w, hwlen, hw⟩ := exists_pair_desc x y
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, L x y = ℓ := ⟨_, rfl⟩
  rw [hℓ] at hi ⊢
  have hpow : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ ℓ - 1 + i := ⟨_, rfl⟩
  have hn1 : n + 1 = 2 ^ ℓ + i := by omega
  have hsize : Nat.size (n + 1) = ℓ + 1 := by
    apply le_antisymm
    · exact Nat.size_le.mpr (by rw [hn1, pow_succ]; omega)
    · exact Nat.lt_size.mpr (by omega)
  have hlen : (natToBits n).length = ℓ := by
    have := length_natToBits n
    omega
  have hval : M.eval (bitsToNat (w ++ natToBits n)) = g x y i := by
    rw [hM w (natToBits n) _ hw, bitsToNat_natToBits]
    simp only [chainTail, Nat.unpair_pair, hℓ, hlen, ite_true]
    congr 1
    omega
  have hpfy : pfy M = M.eval := pfy_eq_of_prefixFree _ hMpf
  have hmem : z ∈ pfy M (bitsToNat (w ++ natToBits n)) := by
    rw [hpfy, hval]; exact hz
  have hKB := KB_le hmem
  rw [List.length_append, hlen] at hKB
  omega

/-! ## The bit-length, then the number's own bits -/

private theorem primrec_pow_nat : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_binaryIndex :
    Primrec fun t : ℕ × ℕ × ℕ => if t.1 = 0 then 0 else 2 ^ (t.1 - 1) + t.2.2 :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp
      (primrec_pow_nat.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
      (Primrec.snd.comp Primrec.snd))

/-- **The easy half of `K(n) ≤ |n| + K(|n|) + O(1)`** (M. Li and P. Vitányi, *An Introduction to
Kolmogorov Complexity and Its Applications*, the prefix complexity chapter): a self-delimiting
description of `n` on the prefix machine of at most `Nat.size n` bits, beyond a description of
`Nat.size n` itself, plus a constant. The bit-length `ℓ = Nat.size n` is described first and
`n - 2 ^ (ℓ - 1)` follows as exactly `ℓ` raw bits (one more than needed, absorbed in the
constant), which `KB_chain_index_le` prices with the empty second argument `0`. -/
theorem KB_le_size_add_KB_size : ∃ c, ∀ n : ℕ, KB n ≤ Nat.size n + KB (Nat.size n) + c := by
  obtain ⟨c, hc⟩ := KB_chain_index_le
    (fun ℓ _ i => Part.some (if ℓ = 0 then 0 else 2 ^ (ℓ - 1) + i)) (fun x _ => x)
    (Computable.partrec primrec_binaryIndex.to_comp) Computable.fst.to₂
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, KB 0 ≤ c₀ := ⟨KB 0, le_rfl⟩
  refine ⟨c + c₀, fun n => ?_⟩
  have hn2 := Nat.lt_size_self n
  have hi : n - 2 ^ (Nat.size n - 1) < 2 ^ Nat.size n := lt_of_le_of_lt (Nat.sub_le _ _) hn2
  have hval : (if Nat.size n = 0 then 0 else 2 ^ (Nat.size n - 1) + (n - 2 ^ (Nat.size n - 1)))
      = n := by
    split_ifs with h
    · exact (Nat.size_eq_zero.mp h).symm
    · have hle : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.mp (by omega)
      omega
  have := hc (Nat.size n) 0 (n - 2 ^ (Nat.size n - 1)) hi n (by simp [hval])
  omega

end PrefixMachine
