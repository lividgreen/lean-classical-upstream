module

public import Combinatorics.LaminarFamily
public import Combinatorics.LinearlyRecurrentWord
public import Combinatorics.PropertyB

/-!
# Axiom audit for the `Combinatorics` library root

Each `#guard_msgs in #print axioms …` below fails the build if the axiom set of the named
declaration drifts from the asserted one.
-/

@[expose] public section

-- Property B: Erdős (1963, Theorem 1), its corollary, the witnesses and the guard family.
set_option linter.style.longLine false in
/-- info: 'PropertyB.of_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PropertyB.of_sum_le

set_option linter.style.longLine false in
/-- info: 'PropertyB.of_card_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PropertyB.of_card_le_two_pow

set_option linter.style.longLine false in
/-- info: 'PropertyB.of_sum_le_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PropertyB.of_sum_le_nonvacuous

set_option linter.style.longLine false in
/-- info: 'PropertyB.of_card_le_two_pow_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PropertyB.of_card_le_two_pow_nonvacuous

set_option linter.style.longLine false in
/-- info: 'PropertyB.not_three_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PropertyB.not_three_pairs

set_option linter.style.longLine false in
/-- info: 'PropertyB.not_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PropertyB.not_singleton

-- The size of a laminar family of nonempty subsets of a nonempty finite set.
set_option linter.style.longLine false in
/-- info: 'Finset.card_add_one_le_two_mul_card_of_laminar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.card_add_one_le_two_mul_card_of_laminar

set_option linter.style.longLine false in
/-- info: 'Finset.card_add_one_le_two_mul_card_of_laminar_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.card_add_one_le_two_mul_card_of_laminar_nonvacuous

-- Linearly recurrent words.
set_option linter.style.longLine false in
/-- info: 'linearlyRecurrent_of_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linearlyRecurrent_of_periodic

set_option linter.style.longLine false in
/-- info: 'LinearlyRecurrent.periodic_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearlyRecurrent.periodic_of_eventually

set_option linter.style.longLine false in
/-- info: 'LinearlyRecurrent.ncard_factors_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearlyRecurrent.ncard_factors_le

set_option linter.style.longLine false in
/-- info: 'LinearlyRecurrent.lt_of_period_stretch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearlyRecurrent.lt_of_period_stretch
