# Reproducing the Lean proof

[Elementary proof](../paper/elementary.pdf) · [Linear statement](../lean/Erdos892/LinearCombined.lean) · [Integer tests](../paper/integers.pdf) · [Series statement](../lean/Erdos892/GridCombined.lean) · [Denominators](../paper/caps.pdf) · [Thresholds](../lean/Erdos892/CapCriterion.lean) · [Quadratic proof](../paper/quadratic.pdf) · [Quadratic statement](../lean/Erdos892/Statements.lean)

Lean proves the linear, quadratic and series classifications, together with real-cutoff simultaneous rounding, the optimal uniform clipping factor, sharp denominator and residue thresholds, and the applications described below. The additional compression from the first paper and its analytic estimates remain written proofs.

## From a fresh checkout

Use Git and [Elan](https://github.com/leanprover/elan). The toolchain is pinned to Lean 4.36.0. The Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All package revisions are in [lake-manifest.json](../lean/lake-manifest.json). Allow space for the Mathlib checkout and cache.

```sh
git clone https://github.com/z0lw/erdos-892-chain-rounding.git
cd erdos-892-chain-rounding
git rev-parse HEAD
cd lean
lean --version
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' Erdos892/*.lean | sort -u)
lake build
lake env lean Check.lean
```

For a historical version, use `git checkout --detach` with its commit hash before entering the Lean directory. The cache step is optional and speeds up the build. It uses the imported Mathlib modules and their dependencies. An unrestricted `lake exe cache get` also works with more disk space. To rebuild and check a prepared checkout from the repository root, run `make formal`.

[Check.lean](../lean/Check.lean) prints the main statements and checks the output of `#print axioms` for the listed theorems with Lean's message guards. The expected list is `propext`, `Classical.choice`, `Quot.sound`. To see the raw lists for two theorems separately, run the following in `lean/`.

```sh
printf '%s\n' 'import Erdos892' '#print axioms PrimitiveGrowth.erdos_892' \
  '#print axioms PrimitiveGrowth.finite_comparison' | lake env lean --stdin
```

For a separate replay of the compiled declarations, including transitive imports, run the following in `lean/` after building. This can take considerably longer than the axiom check. The replay checks the kernel derivations. Reading the statements against the original questions is a separate part of verification.

```sh
lake env leanchecker --fresh --verbose Erdos892
```

## What the statements mean

The index `l` in the code corresponds to a prefix of length $h=l+1$. Sequence indices begin at zero. All positive integers from 1 through each cutoff are counted, including the cutoff. The bounds hold for every index with a common positive constant. A sequence of optimal but incompatible finite sets would require a compactness argument, which is included.

## Linear theorem and uniform rounding

[LinearCombined](../lean/Erdos892/LinearCombined.lean) contains `PrimitiveGrowth.erdos_892_linear`, the three-part result. Its middle conjunct explicitly uses the previous gcd theorem. To build only the general linear tests and uniform rounding in a fresh checkout with the Mathlib dependencies prepared, the following suffices from `lean/`.

```sh
lake build Erdos892.LinearSolution Erdos892.UniformRounding
lake env lean --stdin <<'EOF'
import Erdos892.LinearSolution
import Erdos892.UniformRounding
#print axioms PrimitiveGrowth.simultaneous_contract
#print axioms PrimitiveGrowth.simultaneous_expand
#print axioms PrimitiveGrowth.linear_rows
#print axioms PrimitiveGrowth.uniform_rounding
#print axioms PrimitiveGrowth.GrowthLP.sharp_universal
EOF
```

These two targets do not import [PhalGemini](../lean/Erdos892/PhalGemini.lean). They use Mathlib's Chebyshev bounds through [PrimeSupply](../lean/Erdos892/PrimeSupply.lean). The proof uses shared definitions of order, enumeration, compactness and finite suprema.

| Part of the [elementary paper](../paper/elementary.pdf) | Where to check |
| --- | --- |
| Sections 1–2 | [LinearSolution](../lean/Erdos892/LinearSolution.lean) gives the equivalences for all positive integer inputs. In `linear_rows` the finite vectors have one entry per positive integer up to the prefix length. [LinearRows](../lean/Erdos892/LinearRows.lean) proves equivalence of prime steps with all comparable pairs. [RoundCriteria](../lean/Erdos892/RoundCriteria.lean) provides both compactness directions. |
| Exact factor | [SharpClip](../lean/Erdos892/SharpClip.lean) proves the stronger fractional bound before weakening it to one third. [ClipExtremal](../lean/Erdos892/ClipExtremal.lean) uses chains starting at odd integers, with 1 adjoined. [ClipSharpness](../lean/Erdos892/ClipSharpness.lean) proves the extremal horizon and universal claims. |
| Section 3 | [SparseKernel](../lean/Erdos892/SparseKernel.lean), [SparseCode](../lean/Erdos892/SparseCode.lean), [RoundLoss](../lean/Erdos892/RoundLoss.lean), [SparseClosure](../lean/Erdos892/SparseClosure.lean) and [RoundAnchor](../lean/Erdos892/RoundAnchor.lean) give the counting, factor-removal and error absorption lemmas. |
| Section 4 | [PrimeCells](../lean/Erdos892/PrimeCells.lean), [CleanInput](../lean/Erdos892/CleanInput.lean), [LateTransfer](../lean/Erdos892/LateTransfer.lean), [LastJump](../lean/Erdos892/LastJump.lean) and [TailProfile](../lean/Erdos892/TailProfile.lean) reduce the inputs to full classes. |
| Section 5 | [HeadSupply](../lean/Erdos892/HeadSupply.lean), [LabelSieve](../lean/Erdos892/LabelSieve.lean), [LabelArrays](../lean/Erdos892/LabelArrays.lean) and [UniqueLabel](../lean/Erdos892/UniqueLabel.lean) provide labels for all classes and prove recovery from divisibility. |
| Section 6 | [GridTile](../lean/Erdos892/GridTile.lean), [GridPhase](../lean/Erdos892/GridPhase.lean), [Selection](../lean/Erdos892/Selection.lean), [MeshLoss](../lean/Erdos892/MeshLoss.lean), [BlockMass](../lean/Erdos892/BlockMass.lean) and [Assembly](../lean/Erdos892/Assembly.lean) give the sampling inequality, primitivity and simultaneous count. |
| Final statements | [ChainMass](../lean/Erdos892/ChainMass.lean) turns chain inequalities into potentials. [Simultaneous](../lean/Erdos892/Simultaneous.lean) handles real cutoffs and makes the quantifier order explicit. [UniformRounding](../lean/Erdos892/UniformRounding.lean) starts from the finite chain inequalities in the earlier report and concludes with one infinite primitive sequence. |

The Lean optimum is a supremum with zero included. Its positive lower bounds are used with a small loss when an actual feasible point is required. No compactness theorem for spaces of infinite weight functions is needed.

## Integer tables and prime walks

[GridCombined](../lean/Erdos892/GridCombined.lean) contains `PrimitiveGrowth.erdos_892_series`. The two classifications can be built without the prior gcd theorem. From `lean/` run

```sh
lake build Erdos892.SeriesSolution Erdos892.GridExtension
lake env lean --stdin <<'EOF'
import Erdos892.SeriesSolution
import Erdos892.GridExtension
open PrimitiveGrowth.Flow
#check growth_grid
#check density_all
#check rational_walks
#check extension_iff
#print axioms assembly
#print axioms precision_iff
EOF
```

A walk is indexed by source and target in Lean. The paper writes the second coordinate as the multiplier. Thus Lean's `P a (a*p)` is the paper's $P(a,p)$. Entries off the prime arrows are zero. [PrimeWalk](../lean/Erdos892/PrimeWalk.lean) proves the row sum over multipliers. [WalkTests](../lean/Erdos892/WalkTests.lean) proves `hits_primes`, the hitting recursion over distinct prime divisors, and `grid_iff`, `full_iff` and `walk_iff`.

| Result in [Integer tests](../paper/integers.pdf) | Modules and declarations in `PrimitiveGrowth.Flow` |
| --- | --- |
| Exact finite alternative | [Elimination](../lean/Erdos892/Elimination.lean) proves `Prices.feasible`. [PrimeFlow](../lean/Erdos892/PrimeFlow.lean), [PrefixPrices](../lean/Erdos892/PrefixPrices.lean), [ChainDual](../lean/Erdos892/ChainDual.lean) and [DualRows](../lean/Erdos892/DualRows.lean) give `finite_iff`. |
| A single divergent witness | [FlowMix](../lean/Erdos892/FlowMix.lean) and [FlowSeries](../lean/Erdos892/FlowSeries.lean) give `EveryFlow.uniform` and `series_iff`. [FlowCriteria](../lean/Erdos892/FlowCriteria.lean) connects these to the growth and density questions. |
| One unit and full support | [PrimeSquares](../lean/Erdos892/PrimeSquares.lean) and [Grid](../lean/Erdos892/Grid.lean) establish the error budget. [GridResidual](../lean/Erdos892/GridResidual.lean) and [GridCompletion](../lean/Erdos892/GridCompletion.lean) prove `saturate_dom` and preservation of any fixed prefix. |
| Approximation at all scales | [RefinedGrid](../lean/Erdos892/RefinedGrid.lean), [RefinedWalk](../lean/Erdos892/RefinedWalk.lean) and [ExactWalk](../lean/Erdos892/ExactWalk.lean) prove `rational_dom`, `first_step_loss` and the exact threshold `rational_iff`. |
| Integer certificates | [FiniteGrid](../lean/Erdos892/FiniteGrid.lean) uses bounded vectors. [FiniteBlend](../lean/Erdos892/FiniteBlend.lean) proves `assembly` from any sequence of strict finite violations. [GridExtension](../lean/Erdos892/GridExtension.lean) gives `extension_iff`, the reserve test in Section 6 divided by $a^2$. |
| Main statements | [SeriesSolution](../lean/Erdos892/SeriesSolution.lean) gives `density_all`, `rational_walks`, `real_walks`, `small_walks`, `growth_finite` and `density_finite`. |

The formal proof covers the exact feasibility threshold in the [walk paper](../paper/walks.pdf). Its attainment proof, analytic obstructions, computability arguments and the finite-revision result of the [integer paper](../paper/integers.pdf) are written proofs. The [Python calculations](../check/grid.py) use exact fractions. Their role is to reproduce examples.

## Denominator and residue restrictions

The [denominator paper](../paper/caps.pdf) studies a walk's conditional probabilities. The hit probabilities can have other denominators. In Lean, `Schedule D` requires monotonicity on the naturals and positivity at positive inputs. A schedule on the positive integers can be extended by setting its value at zero to zero. All input exponents in `DensityTest` are positive.

From `lean/`, the following checks are independent of the imported gcd proof.

```sh
lake build Erdos892.UnboundedResidues Erdos892.SlackExample
lake env lean --stdin <<'EOF'
import Erdos892.UnboundedResidues
import Erdos892.SlackExample
open PrimitiveGrowth.Flow.Caps
#check threshold
#check residue_threshold
#check growing_residues
#check linear_guarantee
#check guarantee_le
#check slack_not_attained
#print axioms PrimitiveGrowth.Windows.thin
#print axioms root_counterexamples
EOF
```

| Result | Where to look |
| --- | --- |
| Definitions | [CapCosts](../lean/Erdos892/CapCosts.lean) uses `HasSum` in `Fits` and `Budget`, so a divergent series cannot pass. [CappedWalk](../lean/Erdos892/CappedWalk.lean) defines `Exact`, `Allowed`, `RootFloor` and `Coded`. |
| Threshold for each classification | [CapCriterion](../lean/Erdos892/CapCriterion.lean) proves `threshold`, `exact_iff`, `allowed_iff`, `root_iff` and `residue_threshold`. [UnboundedResidues](../lean/Erdos892/UnboundedResidues.lean) allows the number of residue classes to grow without bound. |
| Domination | [PrimeStretch](../lean/Erdos892/PrimeStretch.lean) and [CapCosts](../lean/Erdos892/CapCosts.lean) compare successive row costs. [RowRounding](../lean/Erdos892/RowRounding.lean), [CappedWalk](../lean/Erdos892/CappedWalk.lean) and [CapComparison](../lean/Erdos892/CapComparison.lean) give `coded_dominate`. |
| Dependence on slack | [IntervalPrimes](../lean/Erdos892/IntervalPrimes.lean) and [PrimeProportion](../lean/Erdos892/PrimeProportion.lean) prove the interval prime estimate by a central binomial coefficient. [PrimeBlocks](../lean/Erdos892/PrimeBlocks.lean) gives `grouped_fee`. [LinearSlack](../lean/Erdos892/LinearSlack.lean) proves the upper and lower bounds, [SlackExample](../lean/Erdos892/SlackExample.lean) the example with target 4. |
| Uniform density obstruction | In `PrimitiveGrowth.Windows`, [PrimeMoments](../lean/Erdos892/PrimeMoments.lean), [WindowStep](../lean/Erdos892/WindowStep.lean) and [ThinWindow](../lean/Erdos892/ThinWindow.lean) prove `thin` and `primitive_thin`. |
| Failure at and above equality | [RootRigidity](../lean/Erdos892/RootRigidity.lean) gives `forced` and `minimum_cheap`. [CheapBands](../lean/Erdos892/CheapBands.lean), [BandInputs](../lean/Erdos892/BandInputs.lean) and [CapObstruction](../lean/Erdos892/CapObstruction.lean) construct both infinite counterexamples against the entire restricted family. |

The [computation paper](../paper/degrees.pdf), including the finite prescription criterion, the corollary for a single infinite residue assignment, the degree spectra and the uniform reductions, has written proofs. The [Python script](../check/caps.py) computes exact finite examples for both papers.

## Quadratic theorem

| File | Declarations and content |
| --- | --- |
| [Statements](../lean/Erdos892/Statements.lean) | `PrimitiveGrowth.erdos_892` expands the three questions. The first and third parts are equivalences. The middle part is Phal and Gemini's affirmative answer to the gcd question. |
| [Numbers](../lean/Erdos892/Numbers.lean) | `growthNumber`, `peakNumber`, `growthNumber_congr`. The numbers use only finitely many entries of the input and real optimization on a finite box. A zero fallback ensures the supremum is defined. |
| [Quadratic](../lean/Erdos892/Quadratic.lean) | `Quadratic.round` uses one fixed antichain `pick` for every ideal. Penalties include all strict successors in the finite ground set, even outside that ideal. |
| [Exact](../lean/Erdos892/Exact.lean) | `round_finite`, `compact`, `test_iff`. The latter is an exact criterion for arbitrary simultaneous lower quotas at nondecreasing cutoffs. |
| [Classification](../lean/Erdos892/Classification.lean) | Range, enumeration, real and integer dilations, and the basic full-box tests. |
| [Interior](../lean/Erdos892/Interior.lean) | `value_shade` keeps a quarter of each positive count in the smaller box. |
| [Coding](../lean/Erdos892/Coding.lean) | `squarefree_encoding` uses the prime assignment of Phal and Gemini. |
| [Packing](../lean/Erdos892/Packing.lean) | `universal_packing`, `pack`, `amplify` use squares of primitive labels. |
| [Horizon](../lean/Erdos892/Horizon.lean) | `cap_horizon` reduces the integer interval to the number of deadlines. |
| [Comparison](../lean/Erdos892/Comparison.lean) | `finite_comparison` gives both bounds for the growth number times the least integer dilation. |
| [Growth](../lean/Erdos892/Growth.lean) and [Density](../lean/Erdos892/Density.lean) | Both uniform and unbounded-subsequence criteria. In particular, failure forces the corresponding numbers to tend to zero. |
| [Labels](../lean/Erdos892/Labels.lean) and [Placement](../lean/Erdos892/Placement.lean) | `dense_square_labels`, `place_at_scale`, `tight_placement`. A square times a squarefree code separates the label from the encoded input under divisibility. |
| [Markers](../lean/Erdos892/Markers.lean) and [Asymptotic](../lean/Erdos892/Asymptotic.lean) | `short_intervals`, `common_labels`, `faster_obstruction`, `asymptotic_placement`. A single label set works for arbitrarily small relative errors. |
| [Limits](../lean/Erdos892/Limits.lean) | `outgrows_iff`, `fits_iff`, `limit_placement` identify both integer conditions with real limits and state the equivalence with one-sided domination. |

Except for `Quadratic` and the upstream module, these declarations are in the `PrimitiveGrowth` namespace. The growth statement even allows nonmonotone positive deadlines. For strictly increasing inputs, incomparable indices and pairwise distinct indices yield the two equivalent gcd conventions explained in the [scope note](scope.md). Both versions are available, as `gcd_case` and `gcd_distinct`. The single-output requirement on the set or sequence is explicit in each statement.

`general` allows the strict bound with a natural-number scale. `strict_peaks` treats the open right endpoint, keeping the original normalization. The dyadic statements also allow the exponent zero. If the first inclusive cutoff is 1, positive density there forces 1 into the set. Primitivity then precludes positive density at unbounded cutoffs. The theorem remains an equivalence in that case.

## Placement statements

The first two sections of the [placement paper](../paper/placement.pdf) are covered by the Lean project. `tight_placement` also permits nondecreasing positive deadlines with repetitions. The error tolerance is fixed before choosing the scale. The explicit threshold in `place_at_scale` is $16384 C(2k)^6$, where $k$ is an integer at least 3 with $k\varepsilon\ge15$.

The theorem `asymptotic_placement` uses two integer formulations of limits. For positive sequences, `Outgrows x b` says that $x_i/b_i$ eventually exceeds every fixed bound. The condition `Fits c x` requires $x_i\le c_i$ everywhere and $c_i/x_i\le1+1/m$ eventually for each positive integer $m$. The theorem `limit_placement` restates the equivalence using Mathlib’s `Tendsto`. The same sequence works for all tolerances. The formal gap bound in `short_intervals` is $131072(j+2)^3$ on dyadic block $j$ for $j\ge64$. The finer gap and placement rates in Sections 3–6 are written proofs.

## Finite counting argument

The formal part of the [counting-function paper](../paper/envelopes.pdf) uses the namespace `PrimitiveGrowth.RankLabels`.

- [Ranks](../lean/Erdos892/Ranks.lean) defines the minimum-label rule with 0 standing for an unmarked prime. It proves primitivity, unique representation in the restricted product count, and the weighted change of order. A prime with multiplicity greater than one is counted just once among the eligible divisors.
- [Periods](../lean/Erdos892/Periods.lean) proves a discrepancy of at most one period on any segment, with a weighted version for decreasing nonnegative weights. A finite list of prime reciprocals may be extended constantly beyond its endpoint.
- [Allocation](../lean/Erdos892/Allocation.lean) turns the occupied positions in a period into a lower bound on an interval. `periodic_transfer` combines the segment and divisibility arguments. Its hypotheses specify eligible primes, how the slots are realized, and which good integers and divisors to retain.

These are finite statements valid for any data satisfying their hypotheses. The existence of the required prime pools, analytic estimates for the exceptional integers and the sharp integral threshold are proved on paper.

## Linear criterion for prescribed density

The [density note](../paper/peaks.pdf) proves a prior criterion of Davis's project by an elementary method. This is a second proof of the density classification. It can be built separately with `lake build Erdos892.PeakCriterion` in the Lean directory. Its imports do not include the Phal–Gemini module. This target uses basic definitions, compactness and real supremum lemmas shared with the quadratic proof.

| Module | Statement or role |
| --- | --- |
| [PeakSieve](../lean/Erdos892/PeakSieve.lean) | A bound for the count of integers without a divisor in the chosen interval, from harmonic sums and periodicity. |
| [PeakFactors](../lean/Erdos892/PeakFactors.lean) | Cost of discarding a large square, and extraction of an odd squarefree cofactor. |
| [PeakMass](../lean/Erdos892/PeakMass.lean) | Transfer of weighted counts using the same potential and multiplier average for every cutoff. |
| [SquareLabel](../lean/Erdos892/SquareLabel.lean) and [PeakImage](../lean/Erdos892/PeakImage.lean) | The first contains the two elementary label lemmas also used in Packing. The second obtains one primitive set by separating the ranks of the threshold set. |
| [PeakParameters](../lean/Erdos892/PeakParameters.lean) | `settings` and `round_peaks` give a single output for all integer cutoffs of fractional density at least $\delta>0$. The constant depends only on $\delta$. |
| [PeakCriterion](../lean/Erdos892/PeakCriterion.lean) | `Feasible`, `Test` and `score` are given directly by finite linear inequalities. The statements `score_criterion`, `often_criterion` and `dyadic_all` include the simultaneous conclusion and the boundary condition on the exponents. |

The linear program has a feasible zero vector. Its supremum in the code includes zero explicitly. A positive lower bound on the suprema is converted to actual feasible vectors with half the lower bound. For a strictly increasing sequence starting at 1 the ordinary fractional test alone does not suffice. The condition that every cutoff be at least 2 is included in `strict_criterion`. This is different from the quadratic test, which already encodes the obstruction at 1.

## Prior proof and license

[PhalGemini.lean](../lean/Erdos892/PhalGemini.lean) is a port of [Phal and Gemini's Lean proof](https://github.com/shubhamphal/erdos-892/blob/60f362be1754a361c2bca8d6663a366afc58a92b/Erdos892.lean) under the [Apache License 2.0](../third_party/Phal-Gemini/LICENSE). The header documents the local compatibility changes. Run `python3 check/upstream.py` from the repository root to download both pinned originals, compare their SHA-256 hashes and reproduce the source edits. The normal Lean build has no dependency on the availability of the upstream proof repository.

The gcd result in both combined theorems uses the complete prior result. The squarefree encoding of the quadratic proof uses the factorization and prime assignment lemmas, including `canonical_triple`, `validTag_base`, `validTag_step`, `tagPrime_spec` and `tagPrime_inj`, from the same source. Their proofs are checked locally. The density and general poset rounding arguments are independent of the prime assignment. The authors of the prior work are not responsible for the new uses of their results.
