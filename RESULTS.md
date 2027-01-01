# lean-classical-upstream: results

The catalogue behind the [front page](README.md): what is new in Lean, what is
proved, and each module's label with its prior art.

## Why it is worth having

Several of these theorems are, as far as a dated search of the Lean 4 libraries
found, proved in Lean here first, in the form stated:

- **Chaitin's incompleteness theorem under consistency alone**, for every
  `Δ₁`-axiomatized consistent extension of `𝗥₀` over Mathlib's universal
  machine, and in Chaitin's additive form, one constant for every theory plus
  the theory's own prefix complexity.
- **The statistical-query model as a model**: the dimension, an oracle
  simulated from samples, the version-space envelope, and parity's lower bound.
- **Learning algorithms verified for correctness and running time in one
  statement**: the conjunctions of Valiant and the decision lists of Rivest,
  on a cost model over Mathlib's codes.
- **Hoeffding's bound for a finite-state Markov chain** under a spectral gap.
- **The category of assemblies** over Kleene's first algebra: Cartesian closed,
  with finite coproducts.
- Time-bounded Kolmogorov complexity, the redundancy bound of a Bayes mixture,
  the columns of a local rule after Jen, and Lucas's criterion at the prime two.

The rest is proved in another Lean library too, and the table below says where;
it is here because other proofs are stated over it, in this repository or in a
library that requires it.

It serves two readers. One needs a result as a dependency: each root imports by
name, and every capstone's axiom set is asserted in the build. The other is
looking for a piece in a shape its natural home could take — Mathlib for
Ville's inequality and the binary Kraft bounds, a computer-science library for
the statistical-query model, a logic library for Chaitin's theorem — and the
labels below say which pieces are new in Lean.

## What is proved here

The short form of each result, grouped by library root. Every module's
docstring carries the full statement and its boundary.

### `AIT` — algorithmic information theory

- **Plain Kolmogorov complexity at two measures**
  (`KolmogorovComplexity.lean`, `KolmogorovBitlen.lean`): the least-index
  measure `K` is uncomputable by the recursion theorem, and so, separately, is
  the **bit-length** measure `Nat.size ∘ encode` (`K_bitlen_not_computable`);
  the second proof runs the argument again because `Nat.size` is not injective
  and the reduction from one measure to the other fails. Boundary: the
  invariance theorem between two machines is not stated at these two measures
  — Mathlib exposes a single fixed universal machine, and the classical bound
  needs two; at the additive measure it is `invariance_general`, additive for
  composition-style interpreters and multiplicative in general.

- **Time-bounded complexity** (`KolmogorovTimeBounded.lean`): `K_t` is at
  least `K`, antitone in the time bound, and equal to `K` from some bound on
  (`K_le_K_t`, `K_t_antitone`, `K_t_eventually`).
- **Levin's coding theorem on a universal prefix machine**
  (`PrefixMachine.lean`, `PrefixMachinePrimrec.lean`, `BitStringPrimrec.lean`,
  `AlgorithmicProbability.lean`, `CodingTheoremWeak.lean`,
  `CodingTheoremBitwise.lean`, `CodingTheoremDecoder.lean`,
  `KraftChaitin.lean`, `CodingTheorem.lean`): a description is a machine
  serialized by the self-delimiting `E` followed by a binary argument, the
  machine made prefix-free by stages (`pfy` — partial recursive uniformly in
  the machine, `pfy_partrec`, over a bit-string layer proved primitive
  recursive); the prefix complexity `KB` is Kraft-summable and below the
  additive `KE` by a constant; its algorithmic probability `QB` is
  lower-semicomputable (`QB_lsc`, a computable dyadic approximation rising to
  it). The theorem comes in two forms. With a logarithmic loss,
  `KB x ≤ k + 2·size k + C` whenever `2^{−k} < μ(x)`, for every
  lower-semicomputable semimeasure `μ` (`coding_theorem_weak`) — a
  self-delimiting header code (`gammaCode`), Markov's bound
  (`card_exceeds_lt`) and a partial recursive decoder with a prefix-free
  domain (`decodeFn`, `prefixFree_decodeFn_dom`), needing no online
  assignment. In Levin's `O(1)` form, `KB x ≤ k + C` (`coding_theorem`), with
  `2^{−KB} ≤ QB ≤ 2^C · 2^{−KB}` (`QB_le_two_pow_mul`): an online
  Kraft–Chaitin assignment carrying its invariant (`kcRun_invariant`) is fed
  the semimeasure's request stream, made total by dummy requests at its
  silent steps at the price of one bit. Each constant is a code's length,
  named rather than computed. Restated multiplicatively at a general
  semimeasure (`coding_theorem_mul`), the theorem makes `QB` a universal
  lower-semicomputable semimeasure — it dominates every one up to a constant
  factor (`QB_universal`), the hypotheses' joint satisfiability witnessed at
  the point mass (`QB_universal_nonvacuous`). Boundary: proved over one fixed
  universal prefix machine, where the classical text fixes its universal
  semimeasure as any maximal one — `QB` is *a* universal semimeasure, not a
  unique object.

- **The prefix machine's textbook inequalities** (`PrefixPairKB.lean`,
  `PrefixModelCost.lean`): subadditivity, `KB (pair x y) ≤ KB x + KB y + c`
  (`KB_pair_le`) — one machine reads two descriptions back to back, the split
  unique because the universal machine's halting domain is prefix-free, and
  the pairing machine's own domain prefix-free in turn
  (`prefixFree_pairMachine_dom`), so no length header is paid — and the model
  cost, `KB x ≤ K_bitlen x + 2 · size (K_bitlen x) + c`
  (`KB_le_K_bitlen_add_two_mul_size`): a plain description made
  self-delimiting at the price of its own length written in the Elias code.
  The chain step beside them (`KB_chain_index_le`, the easy direction of
  the chain rule, Li and Vitányi §3.9): for partial recursive `g` and a
  computable field length `L`, `KB (g x y i) ≤ KB x + KB y + L x y + c` for
  every `i < 2^(L x y)`, one machine reading two descriptions and then exactly
  `L x y` raw bits, the constant fixed before every argument
  (`exists_seqMachine` composes a prefix-free machine with a prefix-free tail).
  At a description of a natural's bit-length followed by exactly that many
  raw bits it gives `KB n ≤ size n + KB (size n) + c`
  (`KB_le_size_add_KB_size`, Li and Vitányi), the easy half of the bound
  `K(x) ≤ |x| + K(|x|) + O(1)`.
  Boundary: constants are code lengths, named rather than computed; no
  converse is proved here, and neither additive form between the plain and
  the prefix complexity is settled.

- **Counting bounds, and the prefix machine's own uncomputability**
  (`PrefixCounting.lean`): a description budget of `L` bits buys at most
  `2^L` naturals, in both currencies and for unrelated reasons — on the
  prefix machine `KB` from its Kraft inequality, each member of the budgeted
  set contributing at least `2^{−L}` to a series bounded by one
  (`finset_card_KB_le`, `card_KB_le`), and on the bit-length measure
  `K_bitlen`, where no Kraft inequality holds, from injectivity into the
  indices below `2^L` (`finset_card_K_bitlen_le`, `card_K_bitlen_le`). Each
  count is stated twice: the `Finset` form carries the bound unconditionally,
  the `Set.ncard` form takes its content from the matching finiteness lemma,
  `ncard` reading `0` on an infinite set. The counts quantify both Chaitin
  theorems' "all but finitely many". And `KB` is uncomputable
  (`KB_not_computable`) by Berry's argument through the
  partial-map invariance rather than a Kleene fixed point: the search for an
  `s` of complexity above `n` is a partial computable map, its domain
  populated by `KB_unbounded`, priced by `KB_partial_map_le` and then by the
  Elias bound. Boundary: uncomputable, not un-enumerable — the graph of
  "`KB(s) ≤ n`" is computably enumerable (`rePred_kleB`); `2^L` is the best
  the Kraft hypothesis gives, a flat semimeasure attaining it, and the strict
  count `KB`'s own totality would buy is not stated; the two counts share
  a constant and nothing else.

- **Prefix-complexity minimality** (`KraftMinimality.lean`): an
  upper-semicomputable `f` — `UpperSemicomputable`, a computable non-increasing
  stage sequence attaining `f` — has `KB ≤ f + c` for some `c` exactly when
  `∑ 2^(-f x)` is summable (`KB_le_add_iff_summable`), the coding theorem's
  minimality reading; the plain bit-length is upper-semicomputable
  (`upperSemicomputable_K_bitlen`), so the first additive form between the
  currencies is exactly the plain Kraft weight's summability
  (`KB_le_K_bitlen_add_iff_summable`), decided here in neither direction; the
  computable witness `2 * Nat.size` re-derives the Elias bound
  (`KB_le_two_mul_size'`).

- **The halting probability, and Chaitin's theorem on its approximations**
  (`HaltingProbability.lean`): the total algorithmic probability
  `haltingProb = ∑' x, QB x`, at most one (`haltingProb_le_one`), and the
  theorem stated at a pair rather than a binary expansion — there is a `c`
  such that whenever `m / 2 ^ n` is a lower approximation within `2 ^ (-n)`
  of it, `n ≤ KB (Nat.pair n m) + c`
  (`haltingProb_prefix_incompressible`), both hypotheses met at every `n`
  by the floor (`haltingProb_prefix_incompressible_nonvacuous`). A
  computable stage mass rising to the halting probability and a computable
  list of the values each stage reveals (`stageMass`, `revealedList`) meet
  two specifications (`HaltingMassSpec`, `HaltingRevealedSpec`), and the
  general statement over any pair meeting them (`haltingProb_prefix_incompressible_of`)
  searches for the least stage past the *shifted* threshold
  `m / 2 ^ n − 2 ^ (-n)`, takes the least value not yet revealed, and prices
  it by `KB_partial_map_le`. Boundary: the pair, not a prefix of the
  expansion; the constant existential; no randomness or irrationality
  stated; the proof is Shen, Uspensky and Vereshchagin's Theorem 100.

### `ChaitinIncompleteness` — Chaitin's theorem and a progression of theories

- **Chaitin's incompleteness theorem over bit-length complexity**
  (`ChaitinIncompleteness.lean`): for every `Δ₁`-axiomatized consistent
  extension of `𝗥₀` — consistency alone, no soundness — the theory proves
  "the bit-length complexity of `s` exceeds `n`" for no `n` at or above the
  bit-length of one fixed-point program (`chaitin_theorem`), so all but
  finitely many such true sentences are unprovable in it
  (`chaitin_true_unprovable`), the exceptions counted at `2^n` at the bound
  `n` (`card_K_bitlen_le`, below), and both hold for every recursively
  enumerable such extension by Craig's trick (`chaitin_theorem_of_RE`,
  `chaitin_true_unprovable_of_RE`); the abstract Berry bound (`chaitin_bound`)
  holds for any computably enumerable relation asserting only true lower
  bounds, and the sentences are Foundation's own Σ₁ representation, negated.
  The constant is a Kleene fixed point's length, named rather than computed.
  The additive form is on the prefix machine `KB` (`ChaitinPrefix.lean`,
  `SerializationParse.lean`, `KBEnumerable.lean`): one program `c₀` fixed for
  every theory, and `n < elen c₀ + KB(⌜e⌝)` at any program `e` enumerating
  the theory's provable sentences of this form — Chaitin's own constant, the
  theory's prefix complexity, under consistency alone (`chaitin_theorem_KB`,
  `chaitin_theorem_KB_RE`), with the true-and-unprovable family at that
  constant (`chaitin_true_unprovable_KB`) and an enumerator exhibited for every
  `Δ₁` theory (`exists_enumerator_chaitin_KB`); proved from two facts, each
  in its own module — a primitive-recursive parser of the serialization with
  its two-way specification (`eParserSpec`) and the computable enumeration of
  "`KB(s) ≤ n`" (`rePred_kleB`) — the hypotheses' joint satisfiability
  witnessed at `𝗣𝗔⁻` (`chaitin_theorem_KB_nonvacuous`). The abstract bound is
  also stated uniformly in a parameter (`ChaitinBoundParam.lean`,
  `chaitin_bound_KB_param`): for a program `E` read as a family of
  enumerators, one constant serves every parameter `z`, the family's claims
  at `z`, when all true, lying below the constant plus `KB z`. Boundary: the enumerator is of the
  theorems, not the axioms; the constant is named, not computed.
- **A progression of theories** (`TheoryProgression.lean`,
  `SentenceSelector`, `selectedSentence_true`, `selectedSentence_unprovable`,
  `progressionTheory_lt_succ`): given a rule selecting, at each theory, a
  sentence true in `ℕ` and unprovable in it, the chain that appends the
  selected sentence at every step — each selected sentence true and unprovable
  in the theory it extends, the chain strictly ascending. These are the finite
  stages of the progressions of Turing (1939) and Feferman (1962).

### `Learning` — the statistical-query model and verified learners

- **Statistical-query learning** — to our knowledge the first formalization of
  the model, beyond its dimension's definition, in any proof assistant
  (`SQObjects.lean`, `SQOracle.lean`, `SQEnvelope.lean`, `SQBounds.lean`): the
  statistical-query dimension as the size of a largest separated subfamily, a
  pigeonhole bound on the candidates that survive pruning, a *linear*
  version-space envelope under 2τ-identifiability by Szörényi's maximality
  argument (`subset_card_le_sqDim_of_ident`, `subset_polyBounded_of_ident`),
  that hypothesis shown necessary by a family of counterexamples, an envelope
  by a net that needs no identifiability (`version_space_net_envelope`), and
  parity's `2^n` lower bound on the dimension from the orthogonality of
  characters.

- **Blum's elimination learner over the parities**
  (`ParityElimination.lean`): on `cslib-frontier`'s mistake-bound model, the
  learner that keeps one equation per miss and predicts by a parity
  satisfying them has mistake bound at most `n` over the parities on `n`
  bits (`mistakeBound_learner_le`; Blum 1998,
  §4).

- **The dual Helly lower bound** (`DualHelly.lean`): on `cslib-frontier`'s
  mistake-bound model, a learner whose hypotheses after the realizable
  histories lie in a class `H` makes `m` mistakes on some realizable sequence
  whenever a set of examples that no member of `H` fits has every `m` of its
  examples fitted by one concept (`exists_mistakes_eq`, `le_mistakeBound`),
  and errs at every round against a concept that no member of `H` equals
  (`exists_stream_mistakes_eq`); the `K − 1` bound of Hanneke, Livni and
  Moran (2021, Remark 1), `K` the dual Helly number.

- **Classes that shatter no two points** (`VCDimensionOne.lean`): over a
  finite family of two-valued functions that are distinct on a finite set of
  points and shatter no two of them, a class of Vapnik–Chervonenkis dimension
  at most one, a family of two members or more has a member alone on its side
  of some point, no other member having its label there
  (`VCDimensionOne.exists_mem_unique_label`); and where the family has one
  more member than there are points, a maximum class, every member has toward
  every other a member that differs from it at exactly one point, where it
  takes the other's label (`VCDimensionOne.exists_step_toward`), so the
  one-inclusion graph of the class is connected. Both are proved from the
  shattering condition alone, by a least side and by removing a member alone
  on its side with its point.

- **A learner verified correct and polynomial-step at once**
  (`DecisionListSolver.lean`): the step model carries a greedy decision-list
  learner verified **both correct and `poly(m,k)`-step** — we believe the
  first learning algorithm mechanically verified for correctness and
  complexity together. Built over it, a **version-space read-off**
  (`DecisionListPredictor.lean`): extending the instance by the query point
  labelled each way and asking the verified solver twice *classifies* the
  surviving candidates — none consistent, all agreeing at the query (the
  answer is forced and returned), or two disagreeing — with its own explicit
  step bound. A **second class** carries both theorems
  (`ConjunctionSolver.lean`, `ConjunctionPredictor.lean`), built in a separate
  module against the solver's public API alone, so the transfer between
  classes is exercised rather than asserted. The same class is
  **learnable from statistical queries** (`DecisionListLearnable.lean`):
  the covering method run on queries over `cslib-frontier`'s model errs at
  most `(4n + 2)·τ` for every distribution and target, in at most
  `(2n + 1)·4n + 2` queries (`decisionList_sqLearnable`), and the class's
  statistical-query dimension is polynomial in `n`
  (`decisionList_sqDim_le`).

- **Bayes-mixture redundancy** (`BayesRedundancy.lean`): a prequential
  mixture's regret is at most the log prior weight of the truth
  (`mixture_regret_log`), and the Hellinger–log inequality turns that into a
  cumulative and an average Hellinger rate (`log_le_hellinger`,
  `cumulative_hellinger`, `average_hellinger_rate`), and into a bound on the
  number of steps at which the one-step error exceeds a tolerance
  (`errorTimes_card_le`).

### `AnytimeValid`, `ErgodicTheory`, `ShannonInfo`, `CodeLayer` — tail bounds, ergodic tools, information and codes

- **Ville's inequality** for non-negative supermartingales (`Ville.lean`) —
  the all-time tail bound anytime-valid inference is built on; absent from
  Mathlib (whose Doob maximal inequality is submartingale-only).
- **Information theory on finite types** (`FiniteInfoTheory.lean`): the
  data-processing inequality and Fano's inequality.
- **Guessing the bits of a string from a short message** (`BitGuessing.lean`):
  for a uniform string of `N` bits and a message about it from an alphabet
  `V`, guessers of each bit that read the message and the earlier bits alone
  (`Causal`) are right on at most `N/2 + √(N ln |V| / 2)` bits on average
  (`sum_hits_le`), by the chain rule for relative entropy, Pinsker's
  inequality at each bit and the Cauchy–Schwarz inequality.
- **Codes and their lengths** (`AdditiveComplexity.lean`,
  `BinaryConstant.lean`, `BinaryKraft.lean`, `PrefixComplexity.lean`): an
  additive self-delimiting program-length measure, a code of logarithmic
  length for a constant, the Kraft–McMillan inequality over binary index
  codes bridged from Mathlib's, and the Kraft inequality of prefix complexity,
  `∑ 2^{−KP} ≤ 1`; and (`ConditionalComplexity.lean`, `RawBitCost.lean`)
  the conditional measure with its program count, and that no code reaches a
  number's bit length within a constant (`exists_KE_gt_size_add`); and that the
  codes' weighted count is finite at a radius above one half, so the codes of
  length at most `L` number at most `(231/200)·(2000/1003)^L` and every
  nonempty finite set `S` of numbers has a member costing at least about
  `1.0043·log₂ |S|` less a constant (`code_weight_sum_le`, `card_codes_le`, `exists_KE_ge_of_card`).
- An integrated port of the **pointwise Birkhoff ergodic theorem** (from
  [lua-vr/pointwise-birkhoff](https://github.com/lua-vr/pointwise-birkhoff),
  Apache-2.0 — see NOTICE).

- **Hoeffding for finite-state Markov chains under a spectral gap**
  (`MarkovHoeffding.lean`, `MixingHoeffding.lean`): every finite-state chain
  with an operator-norm spectral gap has a machine-checked trajectory law and
  satisfies the `MixingHoeffding` tail at it, at an explicit constant
  (`exists_mixingHoeffding_of_gap`, via the transfer-operator induction
  `transferIter_invariant`).
- **Driven systems** (`DrivenColumns.lean`): a sequence in a finite type whose
  next value is, from some step on, a fixed function of its value and of an
  eventually periodic input is eventually periodic
  (`eventuallyPeriodic_of_driven`).
- **Edge periods** (`EdgePeriods.lean`): a triangular system over the two-element
  field, cell `j` rewritten as itself plus a function of the cells below it,
  has every prefix purely periodic with least period a power of two, the period
  at width `m + 1` the period at `m` or twice it, and the cell `m` complemented
  over one period exactly at a doubling (`prefixPeriod_succ_eq_or_eq_two_mul`,
  `prefixPeriod_eq_two_pow`, `apply_add_prefixPeriod_of_eq_two_mul`): Rowland's
  statement at the right bijective rules (2006, §2, Lemmas 1 and 2) and Gravner
  and Griffeath's at the edge cellular automata (2012, §2.3).
- **Columns of a local rule on the line** (`LocalRuleColumns.lean`): for any
  local rule over a finite alphabet and any configuration of the line, the
  columns between two eventually periodic columns are eventually periodic
  (`eventuallyPeriodic_column_between`); rule `90` after `2^j` steps is the sum
  of the cells `2^j` away (`iterate_two_pow_step90`), and any linear rule after `2^j`
  steps is its own combination of the cells `2^j` away, the Frobenius identity in
  characteristic two (`iterate_two_pow_step_linear`), and over `ZMod 3` after
  `3^j` steps the same with the cells `3^j` away, the identity in characteristic
  three (`iterate_three_pow_step_linear`); and from the single seed
  its column at cell `1` is not eventually periodic
  (`not_eventuallyPeriodic_column_step90_single_one`). At a rule injective
  in its left variable whose left border moves, a configuration quiescent to
  the left of a cell and not at it has at most one eventually periodic column
  (`eventuallyPeriodic_column_unique_of_left_injective`), and the mirror holds
  for the right variable
  (`eventuallyPeriodic_column_unique_of_right_injective`), Jen (1990,
  Proposition 3); the hypotheses hold together at rule `90` from the single
  seed (`eventuallyPeriodic_column_unique_of_left_injective_nonvacuous`), and
  the moving border is needed, the right shift having two eventually periodic
  columns (`eventuallyPeriodic_column_unique_of_left_injective_guard`).
- **Pascal's triangle modulo two** (`PascalColumns.lean`): from the single seed,
  rule `90`'s value at cell `a − b` and step `a + b` is `C(a + b, a)` modulo two
  (`step_rule90_single_pascal`), zero at the other cells, and `1` exactly when
  `a` and `b` share no binary digit (`step_rule90_single_eq_one_iff`), by
  Lucas's criterion at the prime two (`choose_add_mod_two_eq_one_iff`). At
  `a = m`, `b = 2m` the criterion says `C(3m, m)` is odd exactly when `m` and
  `2m` share no binary digit (`choose_three_mul_mod_two_eq_one_iff`), which is
  to say when `m` has no two adjacent binary ones (`and_two_mul_eq_zero_iff`):
  the comment of entry A003714 of the OEIS.
- **Rule `22` in the sparse regime** (`Rule22Sparse.lean`): on a configuration
  whose set cells all lie in one coset of `4ℤ` (`SupportInCoset`), one step of
  rule `22` is the sum of the three cells (`step_rule22_eq_of_supportInCoset`),
  two steps are two steps of rule `90` and the image lies in one coset again
  (`iterate_step_rule22_two_eq_rule90`, `supportInCoset_iterate_step_rule90_two`),
  so the two orbits agree at every even time
  (`iterate_step_rule22_two_mul_eq_rule90`), which Rupe and Crutchfield (2018,
  §V) state from a symbolic calculation; from the single cell the row at
  time `2j` is rule `90`'s (`iterate_step_rule22_two_mul_single`), which is
  rule `90`'s row at time `j` with every distance doubled
  (`iterate_step_rule90_two_mul_single_even`,
  `iterate_step_rule90_two_mul_single_odd`): the closed form
  `Q_{2j} = (x² + x⁻²)^j` of Chan-López and Martín-Ruiz (2026, §3), with its
  induction step stated on every such configuration, and their odd row, the
  row at time `2j + 1` as the even row times `x⁻¹ + 1 + x`, the three-cell sum
  (`iterate_step_rule22_odd_single`). The coset hypothesis is load-bearing at
  the two cells `0` and `2` (`not_iterate_step_rule22_two_eq_rule90_off_coset`).
  On a configuration clear at the odd cells, two steps of rule `22` leave the odd
  cells clear and read at the even ones Jen's rule `146` (`rule146`) on the
  *reduction*, the configuration read at the even cells (`reduction`,
  `iterate_step_rule22_two_reduction`), at every even time
  (`iterate_step_rule22_two_mul_reduction`): Lemma 3.1 of Gravner and Griffeath
  (2010), there on states of isolated set cells with odd clear blocks between
  them. The hypothesis is load-bearing at the cells `0` and `1`
  (`not_iterate_step_rule22_two_reduction_off_even`).
- **Rule `18` creates no kinks** (`Rule18Kinks.lean`): a *kink* of a configuration
  over `ZMod 2` is a set cell whose next set cell lies at odd distance, the word
  `1 0^(2n) 1` (`kinkSet`, `kinks`; `kinkSet_finite` keeps the count honest on a
  finitely supported configuration), and one step of rule `18` never increases
  the number of kinks of a finitely supported configuration
  (`kinks_step_rule18_le`; Sabrié and Törmä 2023, §4, after Kůrka 2003, their
  statement on words and this its instance at the word padded with two clear
  cells on each side), proved for every local rule sending `000` and `010` to
  zero and at most one of `011` and `110` to one (`kinks_step_le`; its instance
  at the rules agreeing with rule `90` on the five neighbourhoods without two
  adjacent set cells is `kinks_step_le_of_agree`), by pairing each set cell
  of the image with a set cell of the configuration at distance one.
- **The parity of the kinks of rule `18`** (`Rule18Annihilation.lean`): on a
  finitely supported configuration the number of kinks has the parity of the
  support's width (`Rule18Kinks.kinks_mod_two_of_extremes`), so one step of rule
  `18`, which widens the support by one cell at each end, keeps it
  (`Rule18Kinks.kinks_step_rule18_mod_two`), and a configuration with no kink is
  of one parity (`Rule18Kinks.even_sub_of_kinks_eq_zero`); the kink
  annihilation that Sabrié and Törmä (2023, §4) state and credit to Jen (1990) is
  stated as `Rule18Kinks.JenAnnihilation` and proved in `Rule18Lift.lean`.
- **Jen's kink annihilation, through a lift to rule `90`**
  (`Rule18Lift.lean`): every finitely supported configuration has, after some
  number of steps of rule `18`, at most one kink (`Rule18Kinks.jenAnnihilation`).
  The lift of a configuration inserts one clear cell into
  the gap of each kink (`kinksBelow`, `lift`; the map Jen (1990) calls `G`), and
  `Rule18Kinks.jenAnnihilation_of_lift` proves `JenAnnihilation` from four
  statements, each proved (`liftConjugacy`, `leftmostKinkStep`,
  `rightmostKinkStep`, `liftKinkCells`): that the lift turns a step of rule `18`
  keeping the kink count into a step of rule `90` (`LiftConjugacy`), how the
  leftmost and the rightmost kink move in one step (`LeftmostKinkStep`,
  `RightmostKinkStep`, over `IsLeftmostKink` and `IsRightmostKink`), and where
  the lift puts those kinks and the configuration (`LiftKinkCells`). Were the
  count `c ≥ 2` kept for a power of two `T ≥ D (D + 1)` steps, `D` the lift's
  width, rule `90`'s doubling would split the lift into two copies, while the
  outermost kinks lie at least `D` inside the support's ends, which the order
  of the two kinks forbids. No published proof of the annihilation was found,
  and this proof is not Sabrié and Törmä's or Jen's.
- **The classes of the elementary rules** (`ElementaryRuleClasses.lean`): the
  elementary rule of a Wolfram number (`elementaryRule`), the numbers of the
  rule read right to left and of its conjugate under the exchange of `0` and
  `1` (`reflectNum`, `complementNum`, `elementaryRule_reflectNum`,
  `elementaryRule_complementNum`), two commuting involutions
  (`reflectNum_involutive`, `complementNum_involutive`,
  `reflectNum_complementNum_comm`) whose classes, counted by their least
  members, number 88 (`card_classes`),
  eight of size one, 36 of size two and 44 of size four (`card_classes_one`,
  `card_classes_two`, `card_classes_four`, `sum_classSize`): the count of Li
  and Packard (1990), by kernel decision.
- **Number conservation** (`NumberConservation.lean`): a local rule with a
  flux — an integer `J a b` for each pair of adjacent cells, zero at the empty
  pair, with `f a b c = b + J a b − J b c` (`IsFlux`) — keeps the number of
  ones of every finitely supported configuration of the line, whose image is
  again finitely supported (`ones_step_of_isFlux`, both hypotheses met at once
  in `ones_step_of_isFlux_nonvacuous`); rules 170, 184, 204, 226 and 240 have
  a flux (`exists_isFlux_of_mem`); and among the quiescent elementary rules
  those five are exactly the ones that conserve, and exactly the ones with a
  flux (`conserves_iff`, `exists_isFlux_iff`), the other 123 failing at one of
  four configurations of at most three cells (`counts_iff_mem`). The list is
  Boccara and Fukś's (1998), stated there on cyclic configurations; their
  later characterization by a sum of the rule's values (2002, Theorem 2.1),
  which they credit in general to Hattori and Takesue (1991), is equivalent
  to the flux form at three inputs and is not formalized here. A rule below a
  rule with a flux, its value at most the other's at each triple, never
  increases the number of ones (`ones_step_le_of_le`, its hypotheses met with a
  strict drop in `ones_step_le_of_le_nonvacuous`), and a quiescent elementary
  rule never increases it exactly when it lies below one of the five
  (`ones_step_le_iff`), the other 82 failing at one of the configurations 1,
  11, 101 and 11011: the domination Moreira, Boccara and Goles (2004, §5.2)
  state, and the 46 rules Boccara (2007) lists (`le_conserving_iff_mem`,
  `card_le_conserving`), both there on cyclic configurations.
- **Cheng's necessity bound** (`ChengCCC.lean`): the misidentification and
  forgetting lower bounds of Cheng (2026), Theorem 4
  (`misid_lower_bound`, `forgetting_lower_bound`).

### `Realizability` — assemblies over Kleene's first algebra

- **The assembly category** (`Realizability.lean`, `RealizabilityCCC.lean`,
  `RealizabilityCoproduct.lean`, `RealizabilitySubobject.lean`): Cartesian
  closed (`exp_universal`), with finite coproducts and an initial object
  (`coprod_universal`, `initialAsm_isInitial`), and on the finite fragment a
  subobject classifier and equalizers (`classifier_universal`, `chi_unique`,
  `equalizer_universal`).

### `Combinatorics` — property B, laminar families and linearly recurrent words

- **Erdős's count of two-colourings** (`PropertyB.lean`): a family of finite
  sets of at least two points each, the sum of `2^(−|A_i|)` over which is at
  most one half, has property B, some set meeting every member and containing
  none (`PropertyB.of_sum_le`, Erdős 1963, Theorem 1); so at most `2^(p − 1)`
  sets of at least `p ≥ 2` points have it (`PropertyB.of_card_le_two_pow`).
  The three pairs of three points, at sum three quarters, and a single point
  have no property B (`PropertyB.not_three_pairs`, `PropertyB.not_singleton`).
- **The bound on laminar families** (`LaminarFamily.lean`): a family of
  distinct nonempty subsets of a nonempty finite set `U`, any two of them
  nested or disjoint, has at most `2|U| − 1` members
  (`Finset.card_add_one_le_two_mul_card_of_laminar`), attained on two points
  by their two singletons and the pair
  (`Finset.card_add_one_le_two_mul_card_of_laminar_nonvacuous`); the form for
  nonempty sets of a classical bound (Korte and Vygen, *Combinatorial
  Optimization: Theory and Algorithms*; Schrijver, *Combinatorial
  Optimization: Polyhedra and Efficiency*).
- **Linearly recurrent words** (`LinearlyRecurrentWord.lean`): a word indexed
  from zero is linearly recurrent with constant `L` when every factor of length
  `n` starts within any `L·n` consecutive places (`LinearlyRecurrent`). It has
  at most `L·n` factors of length `n` (`LinearlyRecurrent.ncard_factors_le`),
  an eventual period of it is a period
  (`LinearlyRecurrent.periodic_of_eventually`), and where it has no period,
  `s(k + g) = s(k)` at `N` consecutive places forces `N < L(g + 1)`
  (`LinearlyRecurrent.lt_of_period_stretch`); a word of period `g` is linearly
  recurrent with constant `g` (`linearlyRecurrent_of_periodic`). The facts are
  Durand, Host and Skau's (1999, Theorem 24), with other constants and
  elementary proofs.

## The labels, and where each result stands in Lean

Each module carries one of three labels.

- **Formalized** — first proved in Lean here in the form stated, as far as a
  search of the Lean 4 libraries we know found (the search is dated and scoped
  below); where another library proves a related form, the table names it and
  the next section says what differs.
- **Ported** — proved in Lean by someone else in a form that could not be used
  here, so proved again or re-fitted.
- **Duplicated** — proved in Lean by someone else in a form usable in
  principle, and proved here before we knew of it. A duplicated module is a
  candidate for removal in favour of the original once a bridge to it exists.

Helper modules — lemmas no one wrote down that a classical proof needs — carry
no label: they travel with the theorems whose proofs use them.

The algorithmic-information modules labelled duplicated stay, and why:
Milovanov's library, their original, builds with this package's toolchain but
is not on Lean's module system, and a module file cannot import a file that is
not a module; its theorems are also stated over every optimal prefix machine,
so ours would reach them only through bridge lemmas not yet written. They are
removed in its favour once both obstacles are gone.

The prior-art column was read at the sources on 2026-10-08: Milovanov's
[`kolmogorov-complexity-lean`](https://github.com/AlexeyMilovanov/kolmogorov-complexity-lean),
[`algorithmic-randomness`](https://github.com/cameronfreer/algorithmic-randomness) of Freer,
the Ville proofs in `athanor-ai/pythia`, `RemyDegenne/entropy-mdp` and
`Jiyuan-Tan/CausalSmith`, `Vilin97/lean-pool`, `leanprover/cslib`, and the
pinned Mathlib; Holden's [timed-kt](https://github.com/nickroci/timed-kt),
found later, was read on 2026-10-13, and the `Combinatorics` row's search for property B in Lean and Isabelle was made on 2026-11-08.
The whole column was read again on 2026-11-17, adding
[`cslib-frontier`](https://github.com/cslib-community/cslib-frontier),
Facebook Research's `atlas-lean`, `LeanMachineLearning/LMLExplore`,
`marcmorningstar/lean4-ergodic-theory`, `TOTBWF/lean-rz`, Wolfram Institute's
Rule30PrizeKit, `lhallee/rule30-open`, `DigitalEuan/GLM` and Mathlib's master;
a library dated after the module it names is marked "later than this module".
A label is a claim about that search, not about every Lean file
in existence; corrections are welcome as issues.

| Root | Module | Label | Statement, and its source | In Lean elsewhere |
|---|---|---|---|---|
| `CodeLayer` | `AdditiveComplexity`, `SerializationParse`, `PrefixInvariance` | helper | a self-delimiting serialization of `Nat.Partrec.Code` (a prefix code in Łukasiewicz's sense), its parser, and the invariance of its length | — |
| `CodeLayer` | `BinaryConstant` | helper | a code of length `O(log n)` for the constant `n` | — |
| `CodeLayer` | `RawBitCost` | helper | the binary constant's per-bit price from below, that no code reaches a number's bit length within a constant, by Kraft's inequality, and the encoding's program count below `2^L` by an exponential factor, from its grammar's generating function | — |
| `CodeLayer` | `ConditionalComplexity` | helper | conditional complexity in the serialization's length, the least length of a code mapping `y` to `x`, with its bound by the unconditional one and the conditional program count (Li and Vitányi §2.1) | conditional complexity over its own description methods in `cslib-frontier`, with the symmetry of information |
| `CodeLayer` | `BinaryKraft`, `PriorNormalization` | helper | Kraft–McMillan over binary index codes (Kraft 1949; McMillan 1956), bridged from Mathlib's | Mathlib's `InformationTheory/Coding` |
| `CodeLayer` | `Code.EvalLaws`, `BitStringPrimrec`, `Code.BitGates`, `Code.SizeArith`, `TimeCost`, `PolyTime`, `PolyGrowth` | helper | evaluation laws of Mathlib's codes at every constructor, the search's one-step unfolding among them, bit-string computability, Boolean gates as codes with their cores' certificates and costs public and the bit operations they compute, bit-length arithmetic of pairing and successor, a step-counting and workspace cost model over `Nat.Partrec.Code` with its rfind-free fragment decidable, the polynomial-bound predicate with its normal form and its domain-relative algebra, and, apart so the gates import no asymptotics, the growth facts that place the identity and the second projection outside it | — |
| `AIT` | `KolmogorovComplexity`, `KolmogorovBitlen` | duplicated | plain complexity on `Nat.Partrec.Code` and its uncomputability (Kolmogorov 1965; Shen, Uspensky and Vereshchagin, ch. 1) | Milovanov; `cslib-frontier`, over its own description methods, with the symmetry of information; `atlas-lean` |
| `AIT` | `KolmogorovTimeBounded` | formalized | time-bounded complexity, equal to plain complexity eventually (Li and Vitányi §7.1) | Levin's `Kt`, another time-bounded measure, in timed-kt, later than this module; the same eventual equality for any description method in `cslib-frontier`, later than this module |
| `AIT` | `PrefixMachine`, `PrefixMachinePrimrec`, `PrefixInvarianceKB`, `AlgorithmicProbability`, `CodingTheoremWeak`, `CodingTheoremBitwise`, `CodingTheoremDecoder`, `CodingTheorem`, `KraftChaitin`, `KraftMinimality`, `EliasBound`, `PrefixComplexity`, `PrefixCounting`, `PrefixPairKB`, `PrefixModelCost`, `HaltingProbability` | duplicated | prefix complexity, algorithmic probability, Levin's coding theorem, the Kraft–Chaitin assignment, the textbook inequalities and Chaitin's Ω (Chaitin 1975; Levin 1974; Shen, Uspensky and Vereshchagin, ch. 4 and Thm 100) | Milovanov, over an abstract optimal machine; Freer, a constructed prefix-free machine |
| `AIT` | `StructureFunction` | ported | the 45° slice `α + h_x(α) ≥ K(x) − O(1)` of the structure function (Vereshchagin and Vitányi 2004) | Milovanov, the same inequality with a logarithmic slack and slope one, incomparable with the constant slack here |
| `ChaitinIncompleteness` | `ChaitinIncompleteness`, `ChaitinPrefix`, `KBEnumerable`, `ChaitinBoundParam` | formalized | Chaitin's theorem for `Δ₁` consistent extensions of `𝗥₀`, in the plain and the additive form (Chaitin 1974) | Milovanov, for abstract sound systems; `cslib-frontier`, for computably enumerable sets of sentences, later than this module; Coquand, in Agda |
| `ChaitinIncompleteness` | `TheoryProgression` | formalized | finite stages of a progression of theories, each appending a true unprovable sentence (Turing 1939; Feferman 1962) | — |
| `Learning` | `SQObjects`, `SQOracle`, `SQEnvelope`, `SQBounds` | formalized | the statistical-query model: dimension, oracle simulated from samples, version-space envelope (Kearns 1998; Blum et al. 1994; Szörényi 2009) | `cslib-frontier`, the model with a correlational dimension, Szörényi's lower bound and the simulation by samples, later than this module; lean-pool, the dimension's definition |
| `Learning` | `ConjunctionSolver`, `ConjunctionPredictor`, `DecisionListData`, `DecisionListSolver`, `DecisionListPredictor` | formalized | the conjunctions of Valiant and the decision lists of Rivest, correct and polynomial-step (Valiant 1984; Rivest 1987) | — |
| `Learning` | `DecisionListLearnable` | formalized | the 1-decision lists of Rivest are learnable from statistical queries by the covering method, at tolerance `ε/(4n + 2)` and `(2n + 1)·4n + 2` queries, with their statistical-query dimension bounded (Kearns 1998, §6.1; Rivest 1987) | — |
| `Learning` | `ParityElimination` | formalized | the elimination learner misses at most `n` times over the parities on `n` bits (Blum 1998, §4) | `cslib-frontier`, the halving learner's `log₂` bound, which gives the same count for a learner of another kind |
| `Learning` | `DualHelly` | formalized | a learner whose hypotheses lie in a class `H` misses at least `K − 1` times, `K` the dual Helly number of the concept class relative to `H` (Hanneke, Livni and Moran 2021, Remark 1, from the equivalence-query literature and Littlestone 1988) | — |
| `Learning` | `VCDimensionOne` | formalized | a class of Vapnik–Chervonenkis dimension at most one with two members or more has a member alone on its side of a point, and a maximum one has from every member a step toward every other, its one-inclusion graph connected (the structure of these classes as initial segments of a tree ordering is Ben-David 2015, Theorem 4; the two statements are in the one-inclusion form, proved here without the tree ordering) | `cslib-frontier`, the one-inclusion graph's edge bound and orientation at every dimension, with no statement on connectivity or on maximum classes |
| `Learning` | `BayesRedundancy` | formalized | the Bayes-mixture redundancy bound and the Hellinger–log inequality | — |
| `AnytimeValid` | `Ville` | duplicated | Ville's inequality for non-negative supermartingales (Ville 1939) | `athanor-ai/pythia`, `RemyDegenne/entropy-mdp`, `Jiyuan-Tan/CausalSmith`, `atlas-lean`, `LMLExplore`; Freer for tree martingales; `cslib-frontier` for e-processes over a family of null measures, later than this module (read 2026-12-21); not in Mathlib |
| `ErgodicTheory` | `ErgodicTheory.Birkhoff.PointwiseBirkhoff` | ported | the pointwise ergodic theorem (Birkhoff 1931), vendored from [lua-vr/pointwise-birkhoff](https://github.com/lua-vr/pointwise-birkhoff) | that repository, `atlas-lean` and `marcmorningstar/lean4-ergodic-theory`; not in Mathlib, whose master has the maximal ergodic theorem |
| `ErgodicTheory` | `MarkovHoeffding`, `MixingHoeffding` | formalized | Hoeffding's bound for a finite-state Markov chain under a spectral gap (Fan, Jiang and Sun 2021) | — |
| `ErgodicTheory` | `DrivenColumns` | formalized | a finite system driven by an eventually periodic input is eventually periodic (Endrullis, Hendriks and Klop 2011) | — |
| `ErgodicTheory` | `EdgePeriods` | formalized | the prefix periods of a triangular system over the two-element field are powers of two, staying or doubling with the width, the doubled half the complement (Rowland 2006, §2, at every right bijective rule; Gravner and Griffeath 2012, §2.3, at the edge automata, crediting their 2010 paper) | rule `30`'s edge in Rule30PrizeKit, later than this module |
| `ErgodicTheory` | `LocalRuleColumns` | formalized | a local rule on the line: the columns between two eventually periodic columns are eventually periodic (Jen 1990, §3); rule `90` after `2^j` steps is the sum of the cells `2^j` away (Wolfram 1983), and any linear rule its own combination of the cells `2^j` away, the Frobenius identity in characteristic two (Martin, Odlyzko & Wolfram 1984, Eq. (A.4)) and its form over `ZMod 3` at the cells `3^j` away, under which rule `60` reproduces every finite pattern (Amoroso & Cooper 1971); its column beside the single seed's center is not eventually periodic (Jen 1990, Proposition 2); at a rule injective in an end variable whose border on that side moves, at most one column is eventually periodic (Jen 1990, Proposition 3) | instances at rule `30` in Rule30PrizeKit and at rule `90`, from the single cell, in `lhallee/rule30-open`, both later than this module; the bound of one eventually periodic column was proved at rule `30` first, in Rule30PrizeKit from every configuration with a leftmost set cell and in `lhallee/rule30-open` in its adjacent form, and is stated here over the class |
| `ErgodicTheory` | `Rule22Sparse` | formalized | rule `22` on a configuration supported in one coset of `4ℤ` is rule `90` at every even time, and from a single cell its row at time `2j` is `(x² + x⁻²)^j`, rule `90`'s row `j` with every distance doubled, and its row at time `2j + 1` is that row times `x⁻¹ + 1 + x` (Chan-López and Martín-Ruiz 2026, a preprint, whose induction step on the single-seed orbit is stated here on every such configuration; the agreement at even times on every such configuration is stated by Rupe and Crutchfield 2018, §V, from a symbolic calculation); on a configuration clear at the odd cells two steps of rule `22` are rule `146` on the configuration read at the even cells (Gravner and Griffeath 2010, Lemma 3.1, proved there by a direct verification) | — |
| `ErgodicTheory` | `Rule18Kinks` | formalized | one step of rule `18` never increases the number of kinks, the words `1 0^(2n) 1`, of a finitely supported configuration (Sabrié and Törmä 2023, §4, after Kůrka 2003; stated there on words, with the proof read off a figure, and proved here through an anchor of each image cell for every rule agreeing with rule `90` off adjacent cells that sends at most one of `011` and `110` to one) | — |
| `ErgodicTheory` | `Rule18Annihilation` | formalized | the kinks of a finitely supported configuration have the parity of its support's width, kept by a step of rule `18`, and a configuration with no kink is of one parity; Jen's annihilation stated as a proposition, proved in `Rule18Lift` | Sabrié and Törmä (2023, §4) state the parity for stable words; no Lean statement was found |
| `ErgodicTheory` | `Rule18Lift` | formalized | Jen's kink annihilation for rule `18` (Sabrié and Törmä 2023, §4, crediting Jen 1990), proved through the lift that inserts a clear cell into each kink, the map Jen (1990) calls `G`, which turns a step keeping the kink count into a step of rule `90`; the proof is not theirs | no published proof of the annihilation was found |
| `ErgodicTheory` | `ElementaryRuleClasses` | formalized | the 256 elementary rules fall into 88 classes under reflection and complementation, of sizes one, two and four numbering 8, 36 and 44 (Li and Packard 1990; the numbering is Wolfram's, 1983) | the count of 88 in Rule30PrizeKit and `DigitalEuan/GLM`, later than this module, without the class sizes |
| `ErgodicTheory` | `NumberConservation` | formalized | among the quiescent elementary rules exactly rules 170, 184, 204, 226 and 240 conserve the number of ones, and a rule with a flux conserves it (Boccara and Fukś 1998, 2002); and exactly the 46 rules below one of those five never increase it (Moreira, Boccara and Goles 2004; Boccara 2007); there on cyclic configurations, here on finitely supported ones | — |
| `ErgodicTheory` | `PascalColumns` | formalized | rule `90` from a single cell is Pascal's triangle modulo two (Wolfram 1983), `C(a + b, a)` is odd exactly when `a` and `b` share no binary digit (Lucas 1878, at the prime two), and `C(3m, m)` is odd exactly when `m` has no two adjacent binary ones (a comment of entry A003714 of the OEIS) | Mathlib has Lucas's congruence and no statement at the prime two, nor the parity of `C(3m, m)`; Rule30PrizeKit has the prime-two criterion as digit inclusion, and `cslib-frontier` has it with the count of the odd entries, both later than this module (the frontier's read 2026-12-21); Rocq has the rule-`60` form |
| `Realizability` | `Realizability`, `RealizabilityCCC`, `RealizabilityCoproduct`, `RealizabilitySubobject` | formalized | assemblies over Kleene's first algebra: Cartesian closed, finite coproducts, the finite fragment's subobject classifier (van Oosten 2008; Longley 1995) | lean-pool and Bauer: partial combinatory algebras; `TOTBWF/lean-rz`: an assembly class with identity and composition, no closure |
| `ShannonInfo` | `FiniteInfoTheory` | duplicated | finite entropy, mutual and conditional mutual information, data processing, Fano (Shannon 1948; Cover and Thomas) | the PFR project's entropy API; `cslib-frontier`, over probability mass functions in bits, with the tight Fano bound; `atlas-lean`; not in Mathlib, which has Kullback–Leibler divergence |
| `ShannonInfo` | `BitGuessing` | formalized | a message of `ln \|V\|` nats about `N` uniform bits lets guessers that read it and the earlier bits be right on at most `N/2 + √(N ln \|V\| / 2)` bits on average, by the chain rule for relative entropy and Pinsker's inequality; the bound for indexing with the string's other bits on one side as side information (Nayak 1999, Theorem 2.3, at every position; Bar-Yossef, Jayram, Krauthgamer and Kumar 2004, Lemma 2, at a uniform position with a window of preceding bits), here averaged over the positions with every earlier bit read, a form neither states | — |
| `ShannonInfo` | `ChengCCC` | formalized | the necessity bound of Cheng (2026), Theorem 4 | — |
| `Combinatorics` | `PropertyB` | formalized | a family of sets of at least two points, the sum of `2^(−n)` over their sizes `n` at most one half, has property B (Erdős 1963, Theorem 1) | not in Mathlib; Isabelle's Archive of Formal Proofs has the uniform form, for families of sets of one size |
| `Combinatorics` | `LaminarFamily` | formalized | a laminar family of distinct nonempty subsets of an `n`-set has at most `2n − 1` members, a textbook bound (Korte and Vygen; Schrijver) | a search of Mathlib, `cslib` and `cslib-frontier` found no bound on a laminar family |
| `Combinatorics` | `LinearlyRecurrentWord` | ported | a linearly recurrent word with constant `L` has at most `L·n` factors of length `n`, and with no period no stretch of period `g` as long as `L(g + 1)` (Durand, Host and Skau 1999, Theorem 24, with other constants) | Rule30PrizeKit's `equivalents` library, at Lean v4.35.0, has the notion over lists and the distance of two occurrences over two letters, and does not build at this toolchain (read 2026-12-27); the count of factors was not found in Lean |

## Where the proofs here differ from the literature's

- **Chaitin's theorem under consistency alone, for first-order theories of a
  concrete arithmetic.** The prior Lean treatment states it for abstract formal
  systems under soundness, and the Agda one for a purpose-built machine. Here
  it is over Mathlib's universal machine, for every `Δ₁`-axiomatized
  consistent extension of `𝗥₀`, and in Chaitin's additive form — one constant
  for every theory plus the theory's own prefix complexity — which we have not
  found machine-checked elsewhere.
- **Levin's coding theorem over one fixed machine.** Milovanov proves it over
  an abstract optimal prefix machine; here the machine is built from the
  serialized codes and the theorem is proved over it, on an online
  Kraft–Chaitin assignment verified with its invariant.
- **The statistical-query model as a model.** When this module was written
  only the dimension's definition existed in Lean, and `cslib-frontier` has
  formalized the model since; here the oracle, the envelope and the learners are proved,
  and the cost model lets a learner be verified correct and polynomial-step in
  one statement rather than in a program logic beside the mathematics.
- **Assemblies.** Partial combinatory algebras exist in Lean; the category of
  assemblies over one does not, as far as we found.
