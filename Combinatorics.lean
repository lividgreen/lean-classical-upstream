module

public import Combinatorics.AxiomAudit
public import Combinatorics.BinomialSum
public import Combinatorics.Kneser
public import Combinatorics.Kneser.AxiomAudit
public import Combinatorics.Kneser.Kneser
public import Combinatorics.Kneser.MulStab
public import Combinatorics.PropertyB

/-!
# `Combinatorics`

Finite combinatorics.

Property B, the two-colouring of a family of finite sets with no member of one colour, and
Erdős's count of when it exists; the sum of the binomial coefficients up to `k` against
`(e n / k) ^ k`; Kneser's addition theorem for the `j`-fold sumset of one set, derived from the
two-set Kneser theorem, which is ported here from the Lean library `MiscYD`.

This root module imports every module of the library root, including its axiom audit.
-/
