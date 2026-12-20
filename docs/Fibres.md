# Prime fields and a possible separation of tensor orders

[Research guide](../README.md) · Question 4.7 · 20 December 2026

**[Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) remains open in this work.** Lean proves an exact description of a separating pair. It also proves a sufficient condition for constructing one using different block lengths at different primes.

Start with [FibreGap](../Lean/FibreGap.lean) and [FibreCriterion](../Lean/FibreCriterion.lean). [FibreResults.lean](../Lean/FibreResults.lean) collects the 85 checked declarations. See [verification](../Verification.md) for the pinned inputs, commands and independent results. See the [preceding lift and pool argument](Pools.md).

## One test at a prime

Take nonzero integral representatives $t,u$ of the rational demand and supply, clearing denominators separately. The prime tests use those representatives. Scalar invariance permits the order comparisons over $\mathbb Q$. All sites and local alphabets are finite and nonempty, covering every number of sites in the question. Write $t^q,u^q$ for tensor powers with the indices grouped into words at each site.

Fix $q>0$, prime $p$, catalogue bound $r$ and integer multiplier $d\ge1$. The [Reads test](../Lean/FibreWindow.lean) asks for three things.

1. Make at most $r$ images of $u^q$ in the format of $t^q$ over $\mathbb F_p$. Each image can use fresh local matrices, one at each site acting on its entire word.
2. Choose a finite list of integral arrays $V_j$. Each must reduce into the field-linear span of the images. Its entries must have absolute value at most $2^{Kq}$ where $K=1+\mathrm{rate}(u)+\mathrm{rate}(t)$ uses the imported integral mass bounds.
3. Choose integer coefficients $b_j$ satisfying $d\, t^q=\sum_j b_j V_j$ **over the integers**. All data can depend on the prime.

At $d=1$ this is equivalent to making $t^q$ as a sum of at most $r$ product images over the prime field. Reduce the integer identity in one direction and take $V_1=t^q$ in the other. At $d=p$ reducing the decoded identity loses the demand. Each fixed test is finite in principle. One could enumerate all catalogues and eligible representatives and then test membership in an integer lattice. No practical enumeration bound is asserted.

## Where the orders differ in the test

These two proven criteria both use $r=2^{\lfloor q/s\rfloor}$ and **the same multiplier $d=p$**.

| Order | Equivalent condition |
|---|---|
| Modular $t\preceq_M u$ | For every $s>0,L\ge0$, at every sufficiently large $q$, the test succeeds at every prime $p\le 2^{Lq}$. |
| Ordinary $t\preceq u$ | For every $s>0$, at every sufficiently large $q$, it succeeds at arbitrarily large primes with that $q$ fixed. |

All parameters are integers. In the first line the starting length may depend on $L$. [separation_iff](../Lean/FibreGap.lean) proves that a pair separates the orders precisely when it passes the first line and there is one $s$ at which **each sufficiently large length has only finitely many successful primes**. This strengthens failure of the second line along a subsequence.

[exact_iff_recurs](../Lean/FibreLimit.lean) also characterizes the ordinary order with $d=1$. For each $s>0$, it suffices to find **one** block $q$ with $s(a+1)\le q$ for which $2^a$ images suffice at arbitrarily large primes. Under ordinary comparison one can even find a block working at all sufficiently large primes. [remove_multiplier](../Lean/FibreGap.lean) reduces Question 4.7 to deducing this unscaled condition from the first line above. All lengths and matrices can be redesigned.

## What different primes can contribute together

[dyadic_of_prime_sum](../Lean/FibreSum.lean) gives an additional sufficient condition. For each $s>0$ allow distinct primes with **different** lengths $q_p$ and exponents $a_p$ satisfying $s(a_p+1)\le q_p$. Use genuine unscaled restrictions over the respective prime fields with at most $2^{a_p}$ images. If the finite sums
$$
                         \sum_p\frac{\log p}{q_p}
$$
can be arbitrarily large at every such rate request, then modular comparison holds. If the unscaled recurrence condition fails as well, [primes_separate](../Lean/FibreSum.lean) proves that the pair would separate the orders. These statements use the actual prime fields. There is no compatibility assumption between matrices at different primes. No pair satisfying both conditions has been found.

## Proof guide

* [FibreIntegers](../Lean/FibreIntegers.lean) descends divisibility of integers from the real algebraic integers. If terms with at most $h$ errors vanish in a multilinear expansion, the remaining terms are divisible by the modulus to the power $h+1$.
* [FibreTest](../Lean/FibreTest.lean) applies this to a permutation test. Different pairwise coprime moduli contribute multiplicatively. The integer arrays under test are shared across these moduli while the producing maps can vary. [FibreOrder](../Lean/FibreOrder.lean) gives the two orders by changing the position of a precision quantifier.
* [FibreBatch](../Lean/FibreBatch.lean) and [FibrePrices](../Lean/FibrePrices.lean) repeat a block and retain only terms with few errors. Each exceptional position is produced by coordinate spikes from the nonzero supply. This constructs new products of local maps at the longer length. A common multiple aligns different lengths and shortening covers every large length. See [FibreLength](../Lean/FibreLength.lean).
* [FibrePrime](../Lean/FibrePrime.lean) lifts actual residue-ring entries to integers. Conversely a rational identity can be reduced away from finitely many prime factors of denominators.
* The earlier rounding theorem gives the scaled integer identity for all moduli in an exponential interval. [FibreWindow](../Lean/FibreWindow.lean) turns it into the prime test. Bertrand's postulate supplies a suitably large prime for the reverse implication. At fixed length arbitrarily large primes would exclude even a single permutation witness of unrestricted height.

The outstanding question is whether the finite success sets in the separation criterion can grow as required for any fixed pair.
