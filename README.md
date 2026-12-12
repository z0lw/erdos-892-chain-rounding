# Simultaneous rounding on the divisibility order

[Read the paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Scope and earlier work](docs/scope.md) · [日本語の概要](docs/overview-ja.md)

This repository gives a proposed solution to the general growth question in [Erdős problem 892](https://www.erdosproblems.com/892). A set of positive integers is *primitive* if no two different members divide one another.

**Main theorem.** Suppose nonnegative weights on the positive integers sum to at most one on every finite divisibility chain. Write $F(x)$ for their sum through $x$. For every fixed $D\ge1$, there is one primitive set $A$ such that

$$
 |A\cap[1,x]|\ge c_D F(Dx)\qquad(x\ge2).
$$

The constant $c_D>0$ is independent of the weights. In particular, it works when the average weight tends to zero. Theorem 1.2 also gives the version with no loss of mass and a constant enlargement of the cutoffs. The proof in Sections 2–5 uses no finite experiments.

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

## Reproduce the checks

Use Python 3.10 or newer. The example programs depend only on the standard library. From the repository root run

```sh
python3 check/verify.py
python3 check/criteria.py ordinary growth 1 2 3 4 5 6 7 8 9 10
python3 check/criteria.py ordinary peaks 1 2 3 4 5
python3 check/criteria.py compressed peaks 4 8 12 17 20
```

The first two optima are $1/3$ and $8/21$. Each computation checks a rational feasible solution and a dual upper bound at the same value. The small simplex solver prioritizes transparency and is intended for small examples. The complexity statement in the paper uses polynomial-time rational linear programming.

[The verification script](check/verify.py) also compares against exhaustive enumeration of small primitive sets, checks hand-countable compressed instances and tests the ordering and coverage argument with miniature prime cells. These are finite checks. They do not formally certify the infinite theorem.

To build the PDF using [Tectonic](https://tectonic-typesetting.github.io/), run `make paper`. This writes `build/main.pdf` and leaves the checked-in PDF untouched. The first build may fetch TeX resources. `make verify` and `make examples` run the commands above.

## Status and credit

This is an AI-generated research manuscript by OpenAI Codex, directed by the repository owner. Claude Fable provided mathematical criticism. The paper has not undergone independent human peer review. This release contains the written proof and computational checks. It makes no claim to a complete Lean verification, a priority determination by a third party, or an award.

The [December 3 enumeration proposal](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834), [Phal and Gemini’s gcd theorem](https://github.com/shubhamphal/erdos-892) and [Davis’s project on prescribed density](https://github.com/1337isnot1337/solved-conjectures/tree/8203a4c98295bdfdff7b6b19ee3b616be6020de5/results/erdos-primitive-sequence) are prior work. Our claim concerns uniform rounding at arbitrary densities, the general fractional criterion and the smaller rational test. See [the source comparison](docs/scope.md) for qualifications.
