# Signed permutation tests for two rational tensor orders

[Research guide](../README.md) · Question 4.7 · 20 December 2026

**[Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) remains open in this work.** Both orders now have criteria using the same three coefficients $-1,0,1$. They differ solely in the number of slots one may test. [SignedCriterion.lean](../Lean/SignedCriterion.lean) gives the two equivalences, the universal reduction and its link to the native log-cost-one alternative.

## One finite test

Fix a nonempty finite set $P$ of sites with nonempty finite alphabets $I_p,J_p$. Let $t$ be the demand on $\prod_p I_p$ and $u$ the supply on $\prod_p J_p$. Use integral representatives, clearing each denominator separately. The pointwise equivalences are stated for the integral arrays cast to $\mathbb Q$. The universal result quantifies directly over rational arrays. In particular the results apply to three or more sites.

Set $m=\prod_p|I_p|$. Extend every local supply label by a component from the fixed alphabet
$$
                        L=\{0,1\}\times[2^{m+2}].
$$
The padded supply $u^+((j_p,\ell_p)_p)=u((j_p)_p)$ ignores these extra labels. They will permit edited positions to identify particular colors.

Take $q\ge1$ layers, $d\ge1$ slots and a positive integer $s$. A grid of $qd$ tensors $v_{i,a}$ gives a product tensor. A tuple $\sigma\in H=(S_d)^P$ moves slot $i$ at site $p$ to $\sigma_p(i)$ in **every** layer. At output $x$ the resulting tensor has value
$$
             \prod_{i=1}^d \prod_{a=1}^q
             v_{i,a}\big((x_{\sigma_p(i),a,p})_{p\in P}\big).
$$

A **signed witness** is a choice of weights $g_\sigma\in\{-1,0,1\}$ such that the sum of these permutation operators with weights $g_\sigma$ satisfies two conditions.

1. It kills every product obtained from $qd$ copies of $u^+$ by replacing at most $\lfloor qd/s\rfloor$ individual tensors by arbitrary integral tensors of the same padded format. Replacements can differ at every position. By multilinearity it suffices to use coordinate spikes.
2. It gives a nonzero tensor on $qd$ copies of $t$, using the original demand format.

In Lean see [BallWitness](../Lean/BallBase.lean) and [Signed](../Lean/SignedCriterion.lean). Equivalently, two disjoint sets of permutation tuples give identical sums on all the changed supplies and different sums on the demand.

## Exact quantifiers

Let $D_s(q)$ be the least positive $d$ admitting a signed witness, or $+\infty$ if none exists. This notation restates the explicit integer quantifiers in Lean.

| Order | Required behavior | Lean theorem in `Eto.PermTest` |
|---|---|---|
| Modular $t\preceq_M u$ | For every $s\ge1$ and integer $b\ge0$, eventually $D_s(q)>2^{bq}$. | `dyadic_iff_exponential` |
| Ordinary $t\preceq u$ | For every $s\ge1$, eventually $D_s(q)=+\infty$. | `exact_iff_everyDegree` |

“Eventually” means for **every sufficiently large** $q$. The threshold in the first line can depend on $b$. The unresolved possibility is a fixed pair satisfying the first line for every $s,b$ while admitting finite $D_s(q)$ for one $s$ at arbitrarily large $q$. Establishing this would refute agreement. Excluding it would prove agreement.

[AllDegree.lean](../Lean/AllDegree.lean) proves a stronger necessary bound. Under modular comparison, for each fixed $s,a$ and all sufficiently large $q$, **at every positive degree**, every integer witness has
$$
                       \sum_\sigma |g_\sigma|>2^{a q d}.
$$
For signed witnesses this bounds support size from below. Thus constructing witnesses with support at most $2^{O(qd)}$ would suffice to disprove modular comparison, even at degrees beyond the first line of the table.

## How the proofs work

### Individual edits replace color constraints

The [permutation criterion](Permutations.md) proves weighted permutation criteria with common colorings, sparse exceptions and an interval $m^q\le d\le2^{(m+2)q}$. [BallResult](../Lean/BallResult.lean) exchanges these colorings for the individual edits above, preserving the same integer weights up to changes in the fixed edit fraction.

* In [BallCount](../Lean/BallCount.lean), assign an integral weight $B$ to each blank position and one to each edit. For an edit alphabet of size $c$, put $L_0=4r^2$ and $B=3^{L_0}c+1$. Then $(B+c)^{L_0}\le2B^{L_0}$. If there are at most $qd/(BL_0)$ edits, the number $A$ of distinct reorderings of their slot lists has $A^{L_0}\le2^{2qd}$. The prior small-orbit bound now leaves at most $2^{\lfloor q/r\rfloor}$ colors outside $\lfloor d/r\rfloor$ exceptional slots. [BallSpike](../Lean/BallSpike.lean) and [BallExpand](../Lean/BallExpand.lean) handle arbitrary replacements.
* To impose a coloring, [BallPack](../Lean/BallPack.lean) and [BallColor](../Lean/BallColor.lean) encode regular colors in a short prefix and use the whole word for exceptions. The first component of each extra label distinguishes ordinary and exceptional codes.
* For the forward implications at **unrestricted** degrees there may be more exceptions than available private codes. [ImagePack](../Lean/ImagePack.lean) and [AllDegree](../Lean/AllDegree.lean) expand the exceptional outputs into spikes and name their output coordinates. Repeated occurrences can use the same name. There are at most $m^q$ coordinate names whatever the degree. The transformed linear form has height at most the total absolute mass of the weights. Exact comparison permits arbitrary height.

### Signed sums implement scalar multiplication

Let $U$ be a word alphabet of size at most $2^{cq}$. Permutations on $l$ slots act on lists in $U^l$. To implement a scalar $z$ with $|z|\le N$, seek a signed sum of distinct permutations whose matrix is $z$ times the identity on all lists.

For a set $F$ of already used permutations, [DisjointLift](../Lean/DisjointLift.lean) chooses $M$ permutations so that every quotient of two distinct choices avoids $F$. A maximal packing gives enough choices if $(2|F|+1)M\le l!$. Its $2^M$ subsets have at most $(M+1)^{|U|^{2l}}$ possible sums of action matrices. When the first number is larger, subtract two distinct subsets having the same sum. Translate a surviving term to the identity. Moving all other terms to the opposite side expresses the identity by signs avoiding $F$. Iterate with disjoint supports, then choose the overall sign. [SpareRate](../Lean/SpareRate.lean) proves the needed factorial and power estimates. [SpareLift](../Lean/SpareLift.lean) gives the exact identity on every function of the labels.

### Increasing the degree and keeping a positive edit fraction

Start with an integer witness at degree $d$ of height at most $2^{a q d}$. Let $c$ be the sum of the one-copy entry counts of the demand and padded supply. Put $B=2(a+4(2c+3)+2)$, $l=2d\,2^{Bq}$.

1. [BallPower](../Lean/BallPower.lean) repeats the test on disjoint blocks out to $l$ slots. The product detects the demand. At total edit count at most $\lfloor ql/s\rfloor$, at least one block stays inside the original budget, so the product kills the changed supply. Its coefficient bound becomes $2^{a q l}$.
2. Append $l$ spare slots. For each tuple of permutations on the first $l$ slots, realize its integer coefficient by a signed sum acting simultaneously on the second $l$ slots at every site. A single alphabet containing a pair of words, one from each format, suffices. [Splice](../Lean/Splice.lean) and [SpliceBall](../Lean/SpliceBall.lean) prove the factorization on both formats.
3. The resulting signed witness has degree
$$
                 D=4d\,2^{Bq},\qquad
                 \text{edit budget } \lfloor qD/(2s)\rfloor .
$$
See [SignAmplify](../Lean/SignAmplify.lean). When $a$ is fixed and $d$ is in the prior interval, $D$ is still at most exponential in $q$. For ordinary comparison we can instead choose $a$ separately for each finite witness, giving a finite $D$ with no uniform rate.

The last distinction is essential. Summing these new signs back onto the original slots recovers the original coefficient exactly. The construction does not make that coefficient small. The theorem `q47_iff_degree` reduces the universal problem to `DegreeUpgrade`. The theorem `Tensor.Arrays.deletion_iff_degree_upgrade` makes the same reduction for the native order. Neither supplies the missing implication.

## Verification

See the [aggregate module](../Lean/SignedResults.lean) and the [verification record](../Verification.md).
