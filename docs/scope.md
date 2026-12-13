# What is proved and what was known

The research question is how to recognize possible growth of primitive sets from numerical data. The two original sources used for the statements are the following.

- [Erdős, Sárközy and Szemerédi, pp. 37–38](https://users.renyi.hu/~p_erdos/1970-09.pdf#page=3) ask the general domination question. They discuss the gcd convention and ask the special case on [pp. 41–42](https://users.renyi.hu/~p_erdos/1970-09.pdf#page=7).
- [Erdős, 1980, p. 101](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13) asks for necessary and sufficient conditions both for general domination and for a single primitive set to attain positive density at prescribed powers of two.

The numbering and inclusive dyadic convention follow [Erdős Problems, 892](https://www.erdosproblems.com/892). Section 5 of [the paper](../paper/main.pdf) also deals with the strict endpoint convention. A lower bound on the density means one constant for the entire prescribed sequence.

## Earlier work

| Source | Scope |
| --- | --- |
| [28 July working report](https://erdosproblemaday.com/report/892) | Finite compactness reductions, necessary conditions and some growth families. |
| [Phal and Gemini, 1 December](https://github.com/shubhamphal/erdos-892/tree/60f362be1754a361c2bca8d6663a366afc58a92b) | Their Theorem 1.1 gives a uniform factor of 16,384 for the gcd special case. This is a cited result. |
| [3 December proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834) and [associated records](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7835) | Both classification questions already have an abstract finite-prefix test by counting admissible subsets using inclusion–exclusion. The issue distinguishes the gcd question. |
| [martinezmarcos/open-conjectures, report dated 11 December, commit 6072852 of 12 December](https://github.com/martinezmarcos/open-conjectures/blob/60728522be5d2472115e0888e8d32a232ee5e379/results/erdos892/general-astra.md) | Section 3 poses the uniform rounding conjecture for chain programs at scaled deadlines. Theorem 1 rules out countably many necessary local convergence tests under a continuity and tail condition. Theorem 2 gives a moment criterion at prescribed density deadlines. See also [nested clusters](https://github.com/martinezmarcos/open-conjectures/tree/62a460b6/results/erdos892/nested-clusters). |
| [Davis’s project with OpenAI Codex, 12 December](https://github.com/1337isnot1337/solved-conjectures/tree/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence) | An [exact transport test](https://github.com/1337isnot1337/solved-conjectures/blob/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence/transport.md) for prescribed positive density, and sharper analytic results under additional conditions. The construction divides out factors and uses labels for a bounded number of ranks. The [research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/821) records its scope. |

The [database discussion](https://www.erdosproblems.com/forum/thread/892) and [its proof-claim tab](https://www.erdosproblems.com/forum/thread/892/proof-claims) are useful for status checks but do not capture all these publications. The [proposed Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/pull/8805) is useful for separating the three statements. Its existence does not verify a theorem.

## Contribution of this repository

We found the earlier formulation in section 3 of the [December 11 report](https://github.com/martinezmarcos/open-conjectures/blob/60728522be5d2472115e0888e8d32a232ee5e379/results/erdos892/general-astra.md) during a repeat literature search after the first seven public versions. The timing of the report precedes our initial paper. The report asked for a multiplier depending on the sequence and on the feasible scale $C$. Corollary 1.3 of the [elementary proof](../paper/elementary.pdf) gives $JC$ for an absolute integer $J$, with a single increasing infinite assignment. [UniformRounding.lean](../lean/Erdos892/UniformRounding.lean) starts from the finite chain constraints as stated in that report. We claim the proof and quantitative strengthening, with priority for the conjecture attributed to the report.

Theorem 1.2 of the [first paper](../paper/main.pdf) makes **one** primitive set dominate every cumulative sum of a fractional chain packing, with a uniform loss even at arbitrarily small relative densities. It also permits any fixed horizontal rescaling. Applying this to the fractional program at the original cutoffs gives Theorem 1.1(i) for general domination. Section 2 supplies a second test independent of the divisibility graph and of prime tables. Section 5 proves uniform comparison of the two finite optima.

For example, consider the first ten cutoffs with quotas equal to the cutoffs. A single integral primitive set attaining any positive ratio there must contain 1, so its best ratio is 1/10. The fractional optimum is 1/3. The result allows a universal factor and, for actual domination, a dilation. It does not assert exact finite integrality for simultaneous quotas.

We claim neither the first unrestricted equivalence by any means nor the first answer to the gcd and positive-density questions. The novelty claim is about the stated uniform theorem and the quantitative criteria. The distinction matters because the original questions specify no complexity threshold. A priority assessment could regard earlier enumeration as already sufficient under the literal wording.

## Status of the evidence

The comparison was made on 12 December and updated on 13 December 2026 UTC. It included the original papers, the problem page and discussions, recent public manuscripts, GitHub issues and proof repositories, including the [Open Math Agents proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-892.lean), which states the gcd case. It did not identify an earlier proof of the universal rounding assertion. This is a bounded search. A database flag or failure to find a result cannot certify absolute priority.

The [Justin Sun Prize catalogue entry JSP-000743](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0701-0800.md#JSP-000743) describes growth and density for primitive integer sequences. Its short description matches the subject. The catalogue supplies no direct problem-number mapping in that entry. We do not claim an official determination of correspondence, eligibility or credit.

The document and examples were generated by OpenAI Codex in a session directed by the repository owner. Claude Fable gave read-only mathematical advice and reviewed drafts, including the irregular factor count, the label capacity, order reversal and scale changes. The originating model wrote the proof and code. Automated criticism is fallible. No outside human referee or prize committee endorsement is claimed.

## Companion proof

The single-objective quadratic formula is [Harant's Theorem 7, p. 73](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=1107#page=3) on a comparability graph. Restricting both ends of the penalties to an ideal would lose the simultaneous conclusion. Take a bottom element of weight one half and three incomparable successors of weight one. The restricted singleton score of one half forces inclusion of the bottom, whereas the full score of two demands an antichain with at least two elements. Our formula charges successors from the entire ground set even for the smallest ideal.

The [companion note](../paper/quadratic.pdf) proves simultaneous rounding and an explicit comparison with the optimal dilation, using the prime assignment of [Phal and Gemini, Theorem 5.2](https://github.com/shubhamphal/erdos-892/blob/60f362be1754a361c2bca8d6663a366afc58a92b/paper/erdos_892.pdf). The new modules and the credited port are distinguished in the [formal proof guide](formal.md). The nonconvex formulation alone implies no speedup over enumeration. The efficient finite tests use the first paper.

Adjacent catalogue entries give additional evidence for the topic match. The descriptions at JSP-000740 through JSP-000747 correspond in order to [Erdős 889](https://www.erdosproblems.com/889) through [Erdős 896](https://www.erdosproblems.com/896), including the primorial question immediately before and the divisor function of powers of two minus one immediately after the primitive sequence entry. This comparison is inferential.

## Convergence tests

The use of random divisibility chains and weighted chain covers has important precedents. [Alexeev et al., Remark 1.8 and Example 2.8](https://arxiv.org/abs/2605.00301v1) explain chain–antichain duality and the Mertens weight. [Erdős, 1935](https://users.renyi.hu/~p_erdos/1935-04.pdf) proved the classical weighted convergence result and a divisor-density theorem. [Erdős, Sárközy and Szemerédi, 1967](https://users.renyi.hu/~p_erdos/1967-09.pdf) proved the little-oh improvement of Behrend's bound. Their [1970 account, p. 39](https://users.renyi.hu/~p_erdos/1970-09.pdf#page=5) records a local harmonic bound. Davis's [interval theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence/intervals.md) gives stronger bounds on the possible frequency of positive density peaks.

The [convergence paper](../paper/walks.pdf) uses the running minimum of prime-step hitting probabilities. The exact finite formula is a dual of the chain program. Sufficiency for arbitrary growth relies on the simultaneous rounding theorem in the first paper. The paper also distinguishes a uniform bound on finite programs from a countable list of separate convergence requirements. The countable additive obstruction is a special case of the December 11 report’s Theorem 1. Each summand on a dyadic block depends only on the corresponding exponent bit and therefore satisfies both of that theorem’s locality conditions. The paper gives a short proof for this special case. Its final reductions use the promise that the input sequences are total, computable and strictly increasing.

## Positive integer tables

[Integer tests for primitive sequences](../paper/integers.pdf) proves a more restrictive version of the walk criterion. A unit source suffices with positive integer entries bounded by the square of the target. Every hit probability can be required to have the same square as a denominator. With source $S$ and the corresponding denominator bound $Sn^2$, the worst loss in approximating real walks has order $1/S$. The proof gives a source of strict finite violations, a finite construction of a divergent table from them and an exact condition for keeping a fixed prefix under extension. These parts are formalized.

The earlier obstruction to countable tests is compatible with an effective result for computable inputs. Each computable negative instance has an individually computable divergent witness. One can apply the earlier diagonal argument to rule out any uniformly computable list of fixed legal tables, even on computable instances. The proof addresses separate convergence of all listed series. Boundedness of a sequence of finite maxima is a different criterion. Section 5 also gives a total approximation procedure that permits an arbitrarily slowly growing, computably prescribed bound on revisions per entry.

## Bounds on the conditional probabilities

The [denominator paper](../paper/caps.pdf) asks when the two series characterizations survive restrictions on every probability of moving from $a$ to $ap$. The criteria are separate equivalences, each quantified over all admissible input formats for that question. For nondecreasing positive integer $D$ one needs precisely $\sum_p1/D(p)<1$, with the same threshold for positive multiples of $1/D(ap)$ and for all rationals of denominator at most $D(ap)$, including zero. The proof works for every intermediate class up to a restriction on the first row alone.

Specifying residues of the positive numerators modulo $W(p)$ at every step is possible for all specifications while retaining exactness precisely when $\sum_p W(p)/D(p)<1$, with $W$ also nondecreasing. The paper proves the order of the best uniform comparison factor in terms of the unused mass. The [Lean statements](../lean/Erdos892/CapCriterion.lean) and [quantitative bounds](../lean/Erdos892/LinearSlack.lean) use finite products and the Chebyshev estimates. The local obstruction to density on long intervals is classical. The formal proof includes the needed weaker statement by prime moments on an exact period. The interval estimate for primes follows the central binomial coefficient argument for Bertrand's postulate, using the binomial and primorial bounds in Mathlib.

## Information in a divergent walk

The [computation paper](../paper/degrees.pdf) studies exact finite prescriptions, the degree of an individual divergent witness and uniform search. It characterizes extendible prescriptions for both probability classes. In particular, it distinguishes a forced first row from one with slack. It also treats one fixed infinite residue prescription under a finite weighted sum. The classical weighted Hall argument, the Mertens walk and standard [Weihrauch equivalences](https://arxiv.org/abs/1707.03202v4) are inputs. The degree and extension results are further questions posed here. The results of this paper are not part of the formal proof of the original classification questions.

## Placement and gaps

The [placement paper](../paper/placement.pdf) derives two-sided and asymptotic conditions from one-sided domination. The elementary proof uses the squarefree encoding of the quadratic paper. Its auxiliary construction with one marker prime per block is related to [Tao’s MathOverflow answer](https://mathoverflow.net/a/436064). See also the use of distinct primes to mark ranks in [Martin and Pomerance](https://arxiv.org/abs/1009.1014v2). Neither one-marker construction nor the general idea of using random primes is claimed as new.

For the sharper gap estimate, Section 3 assigns the different blocks in a group distinct products of equal length from several ranges of primes. Sections 4 and 5 instead reserve a random supply of coding primes and use the complementary small primes to adjust the sizes. The polylogarithmic bounds use independence in short intervals for primes larger than the length of the interval. Section 6 shows how one fixed sparse set can work at all scales with a weaker error term, using [McNew’s Theorem 2.2](https://arxiv.org/abs/1809.08355v2) to guarantee enough pairwise coprime candidates. The inputs, and which estimates are formalized, are listed in the paper.

## Counting functions

[Ahlswede, Khachatrian and Sárközy](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/147.pdf) gave large primitive counting functions. [Martin and Pomerance, Theorem 1](https://arxiv.org/abs/1009.1014v2) obtained two-sided order bounds for a family involving slowly varying functions. Assigning primes to the number of prime factors has these precedents. The sharp upper bound on the weighted sum of a primitive set in a tail is due to [Alexeev et al., Theorem 1.1](https://arxiv.org/abs/2605.00301v1).

The [counting-function paper](../paper/envelopes.pdf) uses a periodic assignment to account for the part of a counting profile already realized. Its sufficient condition approaches the same integral threshold as the necessary condition, uniformly over nonincreasing relative lower bounds. This gives a first-order asymptotic for the worst finite dilation, an ordinary convergence test for a class of growth inputs and an exact asymptotic in the slowly varying example. None of the monotonicity hypotheses in these special cases are imposed on the general chain criterion.

## Approximating the minimum dilation

The [scale comparison](../paper/scales.pdf) uses the uniform approximation of the ordinary program by the profile program from the first paper. It combines a scan over powers of two with the clipping argument and a multiple-copy construction. This yields a constant-factor approximation for every increasing list, with a bit complexity bound after grouping. It has a different objective from exact enumeration of feasible tuples.

The proof of the multiple-copy bound replaces the part of an integer supported on a chosen set of primes by a member of one antichain. Proposition 2.2 proves a matching obstruction for this method. It does not assert optimality among all encodings. The elementary square-root obstruction to shrinking all cutoffs leaves a gap in Theorem 1.3. Neither sharp constant is needed for the classification or the approximation theorem.

## An elementary proof of the linear density criterion

The [density paper](../paper/peaks.pdf) uses the prior criterion of [Davis’s project](https://github.com/1337isnot1337/solved-conjectures/blob/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence/transport.md). The proof there divides by a prime in a fixed interval and a bounded power of two, cuts off at a fixed positive weight and marks the ranks with primes. The new proof counts rough integers by disjoint dilates over full periods. It keeps a squarefree cofactor, uses a single weighted count of its possible multipliers and attaches odd squares. All of these arguments and the resulting linear criterion have been formalized in Lean. The proof gives a uniform loss for each fixed positive density. It does not by itself resolve growth inputs with vanishing relative quotas.
