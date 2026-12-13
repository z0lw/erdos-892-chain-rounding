module

public import Erdos892.Statements
public import Erdos892.Placement
public import Erdos892.Asymptotic
public import Erdos892.Limits
public import Erdos892.Allocation
public import Erdos892.PeakCriterion

/-!
# Primitive sequences and simultaneous quadratic rounding

The main statement is `PrimitiveGrowth.erdos_892`.
The quantitative result is `PrimitiveGrowth.finite_comparison`.
This formalization proves the numerical criteria in the companion note.
The placement results are `tight_placement` and `asymptotic_placement`.
The version with real limits is `limit_placement`.
The finite part of the rank construction is in `RankLabels`.
The linear density criterion is `PeakLP.dyadic_all`. Its proof is
independent of the quadratic rounding and prime assignment.
No general fractional rounding or profile theorem is assumed.
-/
