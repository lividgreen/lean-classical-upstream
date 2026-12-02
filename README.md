# lean-classical-upstream

[![CI](https://github.com/lividgreen/lean-classical-upstream/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/lividgreen/lean-classical-upstream/actions/workflows/lean_action_ci.yml)
[![API docs](https://img.shields.io/badge/docs-API%20reference-4c1)](https://lividgreen.github.io/lean-classical-upstream/)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.23257423-blue)](https://doi.org/10.5281/zenodo.23257423)
[![Lean](https://img.shields.io/badge/Lean%204-Mathlib-black)](https://leanprover-community.github.io/)
[![License](https://img.shields.io/badge/license-Apache--2.0-lightgrey)](LICENSE)

Classical theorems of algorithmic information theory, learning theory,
information theory, ergodic theory, realizability and combinatorics, proved in
Lean 4 with Mathlib. Every statement here is already in the literature; the
repository adds its Lean proof. Each module is labelled as first formalized
here, ported, or duplicating a proof in another Lean library.

Developed by Mykola Palamarchuk (independent researcher), with substantial AI
assistance (Claude Code, Anthropic) under the author's direction and review.

[API reference](https://lividgreen.github.io/lean-classical-upstream/) ·
[All results](RESULTS.md) ·
[Labels and prior art, module by module](RESULTS.md#the-labels-and-where-each-result-stands-in-lean)

## Main results

As far as a dated search of the Lean 4 libraries found, these are proved in
Lean here first, in the form stated:

- **Chaitin's incompleteness theorem under consistency alone**, for every
  `Δ₁`-axiomatized consistent extension of `𝗥₀`, over
  [Foundation](https://github.com/FormalizedFormalLogic/Foundation)'s
  arithmetic and Mathlib's partial recursive codes; also in the additive form,
  one constant for every theory plus the theory's own prefix complexity.
- **The statistical-query model**: the dimension, an oracle simulated from
  samples, and the lower bound for parity.
- **Two learning algorithms verified for correctness and running time in one
  statement**: the conjunctions of Valiant and the decision lists of Rivest,
  on a step-counting cost model over Mathlib's codes.
- **Hoeffding's bound for a finite-state Markov chain** under a spectral gap.
- **The category of assemblies over Kleene's first algebra**: Cartesian closed,
  with finite coproducts.
- **Erdős's condition for property B**
  ([`PropertyB.lean`](https://lividgreen.github.io/lean-classical-upstream/docs/Combinatorics/PropertyB.html)),
  time-bounded Kolmogorov complexity, and the redundancy bound of a Bayes
  mixture.

Chaitin's theorem as stated
([`ChaitinIncompleteness.lean`](https://lividgreen.github.io/lean-classical-upstream/docs/ChaitinIncompleteness/ChaitinIncompleteness.html),
namespace `KolmogorovComplexity`):

```lean
-- ChaitinIncompleteness/ChaitinIncompleteness.lean
variable (T : ArithmeticTheory) [T.Δ₁] [𝗥₀ ⪯ T] [FFL.Entailment.Consistent T]

theorem chaitin_true_unprovable :
    ∃ c₀ : Code, ∀ s, codelen' c₀ < K_bitlen s →
      (ℕ↓[ℒₒᵣ] ⊧ chaitinSentence s (codelen' c₀)) ∧ T ⊬ chaitinSentence s (codelen' c₀)
```

The rest — Levin's coding theorem, Ville's inequality, the pointwise ergodic
theorem, Fano's inequality, Kneser's addition theorem and others — is proved in
another Lean library too, and
[RESULTS.md](RESULTS.md#the-labels-and-where-each-result-stands-in-lean) says
where. If we missed a prior formalization, please open an issue: it changes a
label.

## Contents

Nine library roots, each importable on its own:

| Root | Holds |
|---|---|
| `AIT` | plain, time-bounded and prefix Kolmogorov complexity, algorithmic probability, Levin's coding theorem, the Kraft–Chaitin assignment, Chaitin's Ω |
| `ChaitinIncompleteness` | Chaitin's theorem in its plain and additive forms |
| `Learning` | the statistical-query model, the two verified learners, the Bayes-mixture redundancy bound |
| `AnytimeValid` | Ville's inequality for non-negative supermartingales |
| `ErgodicTheory` | the pointwise ergodic theorem, Hoeffding's bound for Markov chains, classical facts on the elementary cellular automata |
| `ShannonInfo` | entropy and mutual information on finite types, data processing, Fano's inequality |
| `Realizability` | assemblies over Kleene's first algebra |
| `Combinatorics` | property B, Kneser's addition theorem |
| `CodeLayer` | the base: a self-delimiting serialization of `Nat.Partrec.Code`, binary Kraft bounds, a step-counting cost model |

Only `ChaitinIncompleteness` needs Foundation, and only `Learning` and
`ShannonInfo` need
[`cslib-frontier`](https://github.com/cslib-community/cslib-frontier).

## Verification standard

- No `sorry`, `admit`, or `native_decide`; standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`).
- 367 `#guard_msgs in #print axioms` guards assert each capstone's exact axiom
  set, so `lake build` fails on any drift.
- CI checks every declaration of every root against the checked-in
  `forgive.yml` with
  [`forgive`](https://github.com/FormalizedFormalLogic/forgive); reproduce it
  with `lake exe forgive <Root>` after a build.
- Every file is a Lean `module` and imports exactly the Mathlib files it uses,
  the vendored Birkhoff port excepted.

## Using it

The toolchain is pinned (`lean-toolchain`, `lake-manifest.json`):

```bash
lake exe cache get
lake build CodeLayer AIT ChaitinIncompleteness Learning AnytimeValid ErgodicTheory Realizability ShannonInfo Combinatorics
```

As a dependency:

```toml
[[require]]
name = "classical_upstream"
git = "https://github.com/lividgreen/lean-classical-upstream"
rev = "<tag>"  # the Releases page lists the tags
```

## Contributing, citation and license

Issues are welcome. A module labelled duplicated or ported is an invitation to
bridge it to the original and delete ours, and anything here that fits Mathlib
or another library is free to move there. The repository is a snapshot of a
private one, so please open an issue before a pull request.

Cite by `CITATION.cff` or the concept DOI
[10.5281/zenodo.23257423](https://doi.org/10.5281/zenodo.23257423), which
resolves to the latest archived version; each tagged version has its own on the
[Releases page](https://github.com/lividgreen/lean-classical-upstream/releases).
Code is Apache-2.0 (`LICENSE`), third-party attribution in `NOTICE`. The
package serves
[lean-reflective-subsystems](https://github.com/lividgreen/lean-reflective-subsystems)
and
[lean-elementary-cellular-automata](https://github.com/lividgreen/lean-elementary-cellular-automata);
the research programme behind them is described at
[www.livid.work/projects/reflective-subsystems](https://www.livid.work/projects/reflective-subsystems/).
