module

public import Combinatorics.Kneser.Kneser

/-!
# Axiom audit for the ported Kneser theorem

Each `#guard_msgs in #print axioms …` below fails the build if the axiom set of the named
declaration drifts from the standard triple.
This pins down that the ported proof of Kneser's addition theorem carries no `sorryAx` and no custom
axiom.
-/

@[expose] public section

set_option linter.style.longLine false in
/-- info: 'Finset.add_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.add_kneser

set_option linter.style.longLine false in
/-- info: 'Finset.add_strict_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.add_strict_kneser

set_option linter.style.longLine false in
/-- info: 'Finset.mul_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.mul_kneser

set_option linter.style.longLine false in
/-- info: 'Finset.mul_strict_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.mul_strict_kneser
