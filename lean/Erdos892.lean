module

public import Erdos892.Statements
public import Erdos892.Placement
public import Erdos892.Asymptotic
public import Erdos892.Limits
public import Erdos892.Allocation
public import Erdos892.PeakCriterion
public import Erdos892.LinearCombined
public import Erdos892.UniformRounding

/-!
# Primitive sequences and simultaneous rounding

`PrimitiveGrowth.erdos_892_linear` and `PrimitiveGrowth.erdos_892`
state the linear and quadratic versions of all three answers.
`linear_rows` uses finite vectors with prime-ratio inequalities.
`simultaneous_contract` and `simultaneous_expand` prove the all-density
rounding theorem for real cutoffs. `GrowthLP.sharp_universal` proves
the sharp clipping constant. `uniform_rounding` gives one absolute
factor for all finite fractional deadline tests. `finite_comparison` quantifies the
quadratic criterion.
The placement results are `tight_placement` and `asymptotic_placement`.
The version with real limits is `limit_placement`.
The finite part of the rank construction is in `RankLabels`.
The linear density criterion is `PeakLP.dyadic_all`. Its proof is
independent of the quadratic rounding and prime assignment.
The separate prime-free compression theorem remains a paper proof.
-/
