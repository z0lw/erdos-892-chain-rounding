# Simultaneous rounding on the divisibility order

[Elementary proof (PDF)](paper/elementary.pdf) · [Linear programs (PDF)](paper/main.pdf) · [Convergence tests (PDF)](paper/walks.pdf) · [Integer tests (PDF)](paper/integers.pdf) · [Denominators (PDF)](paper/caps.pdf) · [Computability (PDF)](paper/degrees.pdf) · [Quadratic tests (PDF)](paper/quadratic.pdf) · [Placement (PDF)](paper/placement.pdf) · [Counting functions (PDF)](paper/envelopes.pdf) · [Dilation (PDF)](paper/scales.pdf) · [Density (PDF)](paper/peaks.pdf) · [Lean proof](docs/formal.md) · [Earlier work](docs/scope.md) · [日本語の概要](docs/overview-ja.md)

This repository gives proposed criteria for the growth and density questions in [Erdős problem 892](https://www.erdosproblems.com/892). A set of positive integers is *primitive* if no two different members divide one another.

**Main theorem.** Suppose nonnegative weights on the positive integers sum to at most one on every finite divisibility chain. Write $F(x)$ for their sum through $x$. For every fixed $D\ge1$, there is one primitive set $A$ such that

$$
 |A\cap[1,x]|\ge c_D F(Dx)\qquad(x\ge2).
$$

The constant $c_D>0$ is independent of the weights. In particular, it works when the average weight tends to zero. Theorem 1.2 of the [first paper](paper/main.pdf) also allows any specified gain in mass with a constant enlargement of the cutoffs. A [second, elementary proof](paper/elementary.pdf) establishes both statements in [Lean 4](lean/Erdos892/Simultaneous.lean). Neither proof uses finite experiments.

**An earlier conjecture.** Section 3 of a [December 11 report](https://github.com/martinezmarcos/open-conjectures/blob/60728522be5d2472115e0888e8d32a232ee5e379/results/erdos892/general-astra.md) asked if fractional chain solutions for all prefixes at $Cb_i$ with quotas $i$ suffice for primitive assignments at a fixed larger scale. They do. One absolute integer $J$ gives a single infinite primitive sequence with $a_i\le JC b_i$ for all $i$. See [the direct formal statement](lean/Erdos892/UniformRounding.lean) and Corollary 1.3 of the elementary proof.

## How to use the criterion

For cutoffs $x_1<\cdots<x_l$ and quotas $q_i>0$, put $X=x_l$. Maximize $0\le t\le1$ over real variables $f_u,z_u$ for $1\le u\le X$, subject to

$$
0\le f_u\le z_u\le1,\qquad z_v\ge z_u+f_v\quad(u\mid v,\ u<v),\qquad
\sum_{u\le x_i}f_u\ge t q_i.
$$

Let $T_l$ be the optimum. **The criterion is $\inf_l T_l>0$.** Theorem 1.1 proves the following equivalences.

| Input, indexed from 1 | Cutoff $x_i$ | Quota $q_i$ | What the criterion decides |
| --- | --- | --- | --- |
| Increasing positive integers $b_i$ | $b_i$ | $i$ | Existence of a primitive sequence $a_i\le Cb_i$ |
| Increasing positive exponents $n_i$ | $2^{n_i}$ | $2^{n_i}$ | Existence of one primitive set with positive density bounded away from zero at these cutoffs |

The condition is a uniform lower bound over all finite prefixes. A single numerical optimum cannot decide the infinite question. Section 2 gives another test with rational data, no prime list, and $\exp(O((\log\log X)^2))$ indices. Equation (2.7) compares the two optima up to absolute factors. The estimates do not give practical rounding constants.

For growth, the first $h$ deadlines can be clipped to $\min(b_i,h)$. Merge equal cutoffs using their largest quota. If $T$ is the original optimum and $T'$ the clipped one, then

$$
  T/3\le \frac{\lceil h/2\rceil T}{\lceil h/2\rceil+(h-1)T}\le T'\le T.
$$

The constant $1/3$ is best possible uniformly in $h$. The [formal proof](lean/Erdos892/ClipSharpness.lean) includes sharpness for each fixed horizon. Only $2h+1$ variables are needed, regardless of deadline sizes. For the comparison inequalities one may use just $v/u$ prime. The [finite-vector statement](lean/Erdos892/LinearSolution.lean) even allows arbitrary order and repetitions of positive integer deadlines.

### A direct Lean proof for prescribed density

For nondecreasing integer cutoffs $X_i\ge2$, take $x_i=q_i=X_i$ in the ordinary program. The [elementary density paper](paper/peaks.pdf) proves in Lean that a positive uniform lower bound on these optima is necessary and sufficient for a single primitive set with $A(X_i)\gg X_i$ for every $i$. The criterion is prior work of [Davis’s project](https://github.com/1337isnot1337/solved-conjectures/blob/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence/transport.md). This proof uses an elementary divisor count and square labels, with no prime distribution estimates.

For strictly increasing exponents starting at zero, the cutoff of 1 would force 1 into the primitive set. The [formal statement](lean/Erdos892/PeakCriterion.lean) includes the additional necessary condition of a positive first exponent. The fractional criterion for density has its own proof independent of the quadratic optimization below.

## A criterion by convergence of series

Start at 1. At $a$ multiply by a prime $p$ with probability $P(a,p)$. Use any table of nonnegative rational probabilities with each row summing to one. Compute

$$
 H(1)=1,\quad H(n)=\sum_{p\mid n} H(n/p)P(n/p,p)\ \ (n>1),\quad
 m(x)=\min_{1\le u\le x}H(u).
$$

Here $p$ ranges over the distinct prime divisors of $n$. The hitting probabilities are calculated by the recursion. No random experiment is required.

- **Growth** is possible exactly when $\sum_i m(b_i)$ converges for every such table.
- **Prescribed density** is possible exactly when $\sum_i 2^{n_i} m(2^{n_i})$ converges for every such table.

The [convergence paper](paper/walks.pdf) proves an exact duality identity for finite prefixes. The simultaneous rounding theorem makes the tests sufficient for a single infinite set. If the requested sequence is impossible, a single table witnesses divergence. No countable list of fixed nonnegative weights can characterize either problem by requiring convergence of all the corresponding sums. This obstruction is a special case of [earlier work on local tests](https://github.com/martinezmarcos/open-conjectures/blob/60728522be5d2472115e0888e8d32a232ee5e379/results/erdos892/general-astra.md). Section 5 also shows that deciding either property on total computable increasing inputs is equivalent to deciding whether a computable binary stream has finitely many ones.

## Integer entries suffice

The [integer test](paper/integers.pdf) assigns an integer $g(a,n)$ from $1$ to $n^2$ to each arrow $a\to n=ap$ with $p$ prime. Start with $c(1)=1$ and put $c(n)=\sum_{a\to n}g(a,n)$ for $n>1$. Require the following inequality for every $a,N\ge1$.

$$
\sum_{\substack{a\to n\\ n\le N}}\frac{g(a,n)}{n^2}\le\frac{c(a)}{a^2}.
$$

Use $H(n)=c(n)/n^2$ in the two series above. Convergence for every such table is necessary and sufficient. One can even require equality in each infinite row. This gives a walk with every prime step positive and every transition into $n$ having denominator at most $n^2$.

For a finite test, take the maximum partial sum over tables stopping at the last cutoff. The criterion is that these maxima stay bounded. Each row comparison can be made with integers. The finite tables need not extend to infinite ones. Section 6 of the paper proves an exact extension condition.

If the input is computable and the requested primitive sequence or set does not exist, there is a procedure that computes a single table with a divergent series. There is no fixed, uniformly computable list of legal tables that works for all computable inputs. The proof and a bound on revisions when the input is read in stages are in Section 5.

[Lean statements](lean/Erdos892/SeriesSolution.lean) include the real and rational walk tests, the integer versions and the two finite criteria. The [combined theorem](lean/Erdos892/GridCombined.lean) adds the prior gcd result. The [finite assembly proof](lean/Erdos892/FiniteBlend.lean) gives a divergence rate from any list of successful finite searches.

## How small can the denominators be?

In the series tests one can restrict the conditional probabilities at $a\to ap$ to positive multiples of $1/D(ap)$. For any nondecreasing positive integer function $D$ this retains the growth characterization for all inputs exactly when

$$
                       \sum_{p\text{ prime}} \frac1{D(p)}<1 .
$$

The same threshold holds separately for prescribed density. It remains sharp if zeros and all reduced denominators up to $D(ap)$ are permitted. In particular, a sufficiently large multiple of $\lceil n(\log\log(n+e^e))^{1+\epsilon}\rceil$ works for any $\epsilon>0$. No constant multiple works at $\epsilon=0$.

The [denominator paper](paper/caps.pdf) also allows an arbitrary prescribed residue of the positive numerator at **every** step modulo $W(p)$, for nondecreasing positive integer $W$. Exactness for every prescription holds precisely when $r=\sum_p W(p)/D(p)<1$. Every real walk then has a rounded walk with the prescribed residues whose hitting probabilities everywhere are at least $c_0(1-r)$ times the originals, with one absolute $c_0>0$. No uniform factor larger than $1-r$ works. Even $1-r$ itself can fail, as shown by the [example with target 4](lean/Erdos892/SlackExample.lean). See the [Lean equivalences](lean/Erdos892/CapCriterion.lean) and [comparison bounds](lean/Erdos892/LinearSlack.lean).

### Computing a divergent witness

For a computable input for which the required primitive set does not exist, and computable $D$ satisfying the strict inequality above, a divergent walk with the prescribed denominator bound is computable exactly when the real $\rho=\sum_p1/D(p)$ is computable. More precisely, the Turing degrees of the walks with divergent score form the full cone above the degree of $\rho$, even after fixing finitely many transition probabilities in any way that admits a witness. Every computably enumerable degree occurs as the least one.

The [computation paper](paper/degrees.pdf) gives an exact extension criterion, including when the first row is forced, and proves the uniform reductions. These results have written proofs. The finite inequalities with forced first row are indexed by primitive subsets and weighted by the total first-step probability of their prime divisors. Section 7 works out two examples by hand.

## A separate proof in Lean

The [companion paper](paper/quadratic.pdf) gives two more numerical tests and an explicit comparison. If $D_h$ is the least integer dilation that works on the first $h$ deadlines, the quadratic test gives a number $G_h$ from just the clipped deadlines with

$$
 2^{-9}\le D_h G_h\le 2^{18}.
$$

The proof combines rounding on all order ideals, a squarefree encoding of the integers and a way to combine multiple primitive sets into one. The two classification questions each have an equivalence in Lean. The affirmative gcd result is prior work by Phal and Gemini. The quadratic tests need no theorem from the first paper. They involve nonconvex optimization and have different computational guarantees.

Read the [main statement](lean/Erdos892/Statements.lean), [numerical definitions](lean/Erdos892/Numbers.lean) and [build instructions](docs/formal.md). With Lean and the pinned dependencies installed, run `make formal` to build the project and check the axiom lists.

## Placing the terms in short intervals

Suppose an increasing sequence $b_i$ passes the growth test. Both of the following properties are equivalent to passing it.

- For every $\varepsilon>0$ and every sufficiently large real $D$, there is one primitive sequence with $Db_i\le c_i\le(1+\varepsilon)Db_i$ for every $i$.
- For every increasing sequence of positive integers $x_i$ with $x_i/b_i\to\infty$, there is one primitive sequence satisfying $c_i\ge x_i$ for all $i$ and $c_i/x_i\to1$.

[The placement paper](paper/placement.pdf) gives elementary proofs of both equivalences, formalized in Lean. Theorem 1.2 gives a stronger upper endpoint $(D+O((\log D)^2))b_i$ and a related estimate for varying targets. Theorem 3.1 constructs a primitive set with gaps at most $(\log x)^{1+o(1)}$. These quantitative improvements have written proofs. The common set in this gap estimate is independent of the input sequence.

## When one ordinary sum suffices

For strictly increasing positive integers $b_i$, let $S_h$ be the sum of $1/(b_i\log(2b_i))$ over $1\le i\le h$. If $b_i/i$ is nondecreasing, the [counting-function paper](paper/envelopes.pdf) proves

$$
 D_h=S_h+O((1+S_h)^{9/10}).
$$

In particular the worst case over all lists of length $h$ has $D_h\sim\log\log h$. It occurs at $b_i=i$. For infinite lists it suffices that $b_i/i\le C b_j/j$ whenever $i\le j$, for a fixed $C$. Then convergence of this one series characterizes growth, and one can match $b_i$ asymptotically from above.

There is also a counting-function version. Suppose $G$ is positive, nondecreasing and unbounded, with $G(x)/x$ nonincreasing on a half-line starting at $x_0>1$. A primitive set with counting function asymptotic to $G$ and eventually at most $G$ exists exactly when

$$
 \int_{x_0}^\infty \frac{G(t)}{t^2\log t}\,dt<\infty.
$$

The monotonicity assumptions are important. The main construction labels primes in proportions depending on the unused part of the integral. Sharpness of the leading constant uses [Alexeev et al., Theorem 1.1](https://arxiv.org/abs/2605.00301v1).

## Estimating the least dilation for any list

The [dilation paper](paper/scales.pdf) gives a constant-factor estimate for $D_h$ on arbitrary increasing inputs. Try $d=1,2,4,\ldots$ through the first power of two at least $2h$. At each $d$ run the ordinary or compressed program with cutoffs $\min(d b_i,h)$ and quotas $i$. Call the results $T(d)$ and $U(d)$. Then

$$
  \max_d T(d)^2/d\ \asymp\ \max_d U(d)^2/d\ \asymp\ 1/D_h.
$$

Every maximizing scale is itself within absolute factors of $D_h$. After grouping, the compressed scan takes $\exp(O((\log\log(h+3))^2))$ bit operations with a polynomial-time rational LP algorithm. The paper also gives a general way to merge $m$ primitive sets, permitting repetitions, with one distinct output per input occurrence and size factor $O(m\sqrt{\log(2+\log m)})$.

## Reproduce the checks

Use Python 3.10 or newer. The example programs depend only on the standard library. From the repository root run

```sh
python3 check/verify.py
python3 check/criteria.py ordinary growth 1 2 3 4 5 6 7 8 9 10
python3 check/criteria.py ordinary peaks 1 2 3 4 5
python3 check/criteria.py compressed peaks 4 8 12 17 20
python3 check/criteria.py ordinary growth 1 3 5 1000000 1000000000 --clip
python3 check/walks.py growth 1 2 3 4 5 6 7 8 9 10 --rows
python3 check/walks.py peaks 1 2 3 4 5
python3 check/grid.py growth 1 2 3 4 5 6 --enumerate --rows
python3 check/grid.py peaks 1 2 3 4 5 --source 16
python3 check/caps.py
python3 check/placement.py
python3 check/ranks.py
python3 check/scales.py 1 2 3 4 5 6 7 8 9 10 --exact
python3 check/scales.py 1 3 5 1000000 1000000000 --exact
```

The first two optima are $1/3$ and $8/21$. The clipped growth optimum is $3/7$. The two walk maxima are $3$ and $21/8$. They are reciprocal to the corresponding chain optima without the cap $t\le1$. Each LP computation checks a rational feasible solution and a dual upper bound at the same value. The small simplex solver prioritizes transparency and is intended for small examples. The complexity statement in the paper uses polynomial-time rational linear programming.

The [integer example](check/grid.py) with six consecutive deadlines gives an unrestricted real optimum of $8/3$, a finite integer maximum of $373/150$ and a maximum of $211/90$ among extendible tables. The exhaustive `--enumerate` option is intended for tiny cutoffs. In `peaks` mode, `grid.py` uses the weights $2^{n_i}$ in the series, hence cumulative quotas. The older `walks.py` example uses quotas $2^{n_i}$. The two formulations agree on the infinite question.

The [denominator example](check/caps.py) rounds a rational optimum with the numerator parity determined by $a+p$ and denominator $2^{ap}$. For ten consecutive deadlines this changes the score from $3$ to $37/16$. For the first three positive exponents the scores are $7/2$ and $9/4$. Separately, under the forced first row from Section 7 of the computation paper, two independent formulations give the respective real optima $95/48$ and $15/8$. The script also checks prefix decoding using reduced denominators.

The [placement example](check/placement.py) starts with squarefree inputs and rational targets differing by just one third. The terms change order when sorted. The largest relative error after sorting is under 2.8%, within the guaranteed 25% for this choice of parameters.

The [rank example](check/ranks.py) labels two small pools of primes. Of 5,559 selected integers in $(3000,65000]$, the program obtains 3,982 as products in the construction. It checks the regrouped lower bound $6115/7$ with exact fractions, including incomplete periods and repeated prime divisors.

The [scale scan](check/scales.py) reports both rational estimates. The optional `--exact` enumerates primitive witnesses and is suitable only for tiny lists. The least dilations for the two examples are 3 and 2, respectively.

[The verification script](check/verify.py) also compares against exhaustive enumeration of small primitive sets, checks hand-countable compressed instances and tests the ordering and coverage argument with miniature prime cells. These are finite checks. They do not formally certify the infinite theorem.

To build the PDFs using [Tectonic](https://tectonic-typesetting.github.io/), run `make paper`. This writes `main.pdf`, `walks.pdf`, `quadratic.pdf`, `placement.pdf`, `envelopes.pdf`, `scales.pdf`, `peaks.pdf`, `elementary.pdf`, `integers.pdf`, `caps.pdf` and `degrees.pdf` to `build/` and leaves the checked-in PDFs untouched. The first build may fetch TeX resources. `make verify` and `make examples` run the commands above.

## Status and credit

This is an AI-generated research manuscript by OpenAI Codex, directed by the repository owner. Claude Fable provided mathematical criticism. The paper has not undergone independent human peer review. The formal proof covers the ordinary linear and quadratic criteria, the series criteria with integer tables and prime walks, the sharp denominator thresholds and comparison bounds, the general simultaneous rounding theorem, sharp clipping, elementary placement results and finite counting arguments for prime labels. The profile compression, computability arguments, scale estimates and analytic counting-function theorems have written proofs. There has been no external determination of priority or award.

The [December 3 enumeration proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834), [Phal and Gemini’s gcd theorem](https://github.com/shubhamphal/erdos-892) and [Davis’s project on prescribed density](https://github.com/1337isnot1337/solved-conjectures/tree/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence) are prior work. The main new assertions concern the proof of uniform rounding at arbitrary densities, the resulting general fractional criterion and the smaller rational test. The conjecture about the fractional criterion predates this project. The companion paper includes a separate quantitative comparison. See [the source comparison](docs/scope.md) for qualifications.
