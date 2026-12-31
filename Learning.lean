module

public import Learning.AxiomAudit
public import Learning.BayesRedundancy
public import Learning.ConjunctionPredictor
public import Learning.ConjunctionSolver
public import Learning.DecisionListData
public import Learning.DecisionListLearnable
public import Learning.DecisionListPredictor
public import Learning.DecisionListSolver
public import Learning.DualHelly
public import Learning.ParityElimination
public import Learning.SQBounds
public import Learning.SQEnvelope
public import Learning.SQObjects
public import Learning.SQOracle
public import Learning.VCDimensionOne

/-!
# `Learning`

Learning theory.

Statistical-query learning (the statistical dimension, oracles, objects and the version-space
envelope), polynomial-time solvers and predictors for conjunctions and one-decision lists, the
elimination learner of the parities with its mistake bound, the redundancy of Bayes mixtures, and
the one-inclusion graph of a class that shatters no two points.

This root module imports every module of the library root, including its axiom audit.
-/
