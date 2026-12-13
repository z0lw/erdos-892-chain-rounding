module

public import Erdos892.Statements
public import Erdos892.Placement
public import Erdos892.Asymptotic
public import Erdos892.Limits
public import Erdos892.Allocation
public import Erdos892.PeakCriterion
public import Erdos892.LinearCombined
public import Erdos892.UniformRounding
public import Erdos892.GridCombined
public import Erdos892.GridExtension
public import Erdos892.UnboundedResidues
public import Erdos892.SlackExample

/-!
# Primitive sequences and simultaneous rounding

`PrimitiveGrowth.erdos_892_linear`, `PrimitiveGrowth.erdos_892_series` and
`PrimitiveGrowth.erdos_892` state three versions of all the answers.
The integer tests are in `Flow.growth_grid` and `Flow.density_grid`.
`Flow.rational_walks` gives the two series tests of the convergence paper.
`Flow.rational_iff` gives the exact finite threshold.
`Flow.extension_iff` characterizes extension of finite tables. `Flow.assembly`
constructs one divergent table from finite certificates.
`Flow.Caps.threshold` and `Flow.Caps.residue_threshold` characterize
which denominators and residue restrictions preserve both series tests.
`Flow.Caps.growing_residues` allows unbounded alphabets.
`Flow.Caps.linear_guarantee` and `Flow.Caps.guarantee_le` give the
optimal dependence on the unused fraction up to an absolute constant.
`Flow.Caps.slack_not_attained` rules out the full unused fraction. The local
obstruction in the necessity proof is `Windows.thin`.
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
