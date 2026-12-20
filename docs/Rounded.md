# Recovering a tensor power from two rounded arrays

[Research guide](../README.md) · Question 4.7 · 20 December 2026

**[Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) remains open here.** The two-error order can be described entirely by exact reconstruction from two integral arrays close to the same real span. If the order differs from ordinary asymptotic restriction, it forces exponentially long lists in which every pairwise difference is expensive even though each addition has a cheap correction.

See [the equivalence](../Lean/NearOrder.lean), [the obstruction](../Lean/NearCarry.lean), [the aggregate module](../Lean/NearResults.lean) and [verification](../Verification.md). See the [signed permutation tests](Signs.md) for the preceding criterion. The new arguments take a different route from the short linear tests established in that dependency chain.

## The two-point equivalence

Use integral representatives $t,u$ for demand and supply. A positive integer $q$ denotes the number of copies. Every matrix acts on a whole word at its own site. The sites and their alphabets are finite and nonempty. A **binary image** is the output $A_i$ of applying one matrix with entries in $\{0,1\}$ at each site of $u^{\otimes q}$. Its entries are integers and may have either sign.

[Eto.Near.dyadic_iff_points](../Lean/NearOrder.lean) proves the following equivalence for the integral arrays viewed over $\mathbb Q$. For arbitrary rational tensors one clears a common denominator for each separately, using the earlier rescaling results.

The modular comparison $t\preceq_M u$ holds if and only if, for every integer $L\ge0$ and real $\epsilon>0$, **at every sufficiently large $q$** there are

* a list of $r\le e^{\epsilon q}$ binary images $A_1,\ldots,A_r$,
* two integral arrays $v,z$ of the demand format at length $q$, and
* integers $m\ge0$, $b_1,\ldots,b_r$

such that
$$
                 t^{\otimes q}=v+2^m z+\sum_i b_i A_i .
$$
Each $x\in\{v,z\}$ admits a real linear combination with
$$
        |f_i|\le1,\qquad
        \left\|x-\sum_i f_i A_i\right\|_\infty <2^{-Lq}.
$$
The coefficients $f_i$ can differ between the two arrays. The binary images are shared, and one coefficient list must work across all entries of its array. This is ordinary entrywise accuracy. There is no rounding term left on the right of the exact reconstruction. The exponent $m$ and integers $b_i$ in the criterion have no prescribed upper bound.

At each coordinate $j$, integrality yields
$$
          |x(j)|\le\sum_i |A_i(j)|\le r\left(\sum_a|u(a)|\right)^q.
$$
In particular this size bound is independent of the accuracy exponent $L$. See [Close.bound](../Lean/NearBasic.lean).

### Why the equivalence holds

Start from the short-mask condition equivalent to the modular comparison. For the required block length set $T=t^{\otimes q}$. The prior finite Fourier theorem gives real $d_i$ and an integral $z$ with
$$
             T=\sum_i d_i A_i+M z+e,\qquad
             M=2^m,\quad |d_i|\le M,\quad \|e\|_\infty<M^{-1}.
$$
The proof chooses $m=Cq$ so large that $(\|T\|_\infty+1)2^{Lq}\le M$. It uses the short tests with rate $13C$. Set $b_i=\lfloor d_i\rfloor$ and $v=T-M z-\sum_i b_i A_i$. The approximating coefficient lists are $d_i-b_i$ for $v$ and $-d_i/M$ for $z$. For the latter, the residual is $(T-e)/M$. This gives the forward implication with explicit bounds.

Conversely an integral linear form of coefficient mass less than $2^{Lq}$ that annihilates the $A_i$ has absolute value less than one on each of $v,z$. Both values are integers, so they vanish exactly. The reconstruction then gives zero on $T$. Increasing $L$ by the one-copy entry count pays for converting the coefficient maximum in the short tests to a sum. This works even if the final integers in the reconstruction are enormous. [NearBasic](../Lean/NearBasic.lean) contains the finite proof and [NearOrder](../Lean/NearOrder.lean) supplies the quantifiers.

## What a separating pair would force

At a fixed length $q$, write $c_q(x)$ for the number of images of $u^{\otimes q}$ needed to sum to $x$ over $\mathbb Q$, taking infinity if impossible. [Cost](../Lean/NearCost.lean) uses the inequality form of this definition. The local maps here are wholly unrestricted rational matrices. They may all change from one term to the next.

Suppose $t\preceq_M u$ but $t\not\preceq u$.

1. By the prior single-power theorem, some $\eta>0$ has $c_q(t^{\otimes q})>e^{\eta q}$ for **every** positive $q$. Otherwise one could repeat one cheap exact block per requested rate and handle the bounded final remainder separately.
2. For a small enough list in the two-point theorem, at least one of $v,z$ must satisfy $c_q(x)>e^{\eta q/2}$ at large $q$. Indeed two cheap realizations and the list would give at most $3e^{\eta q/2}$ images. A scalar can be absorbed at any one site. [instability and exact_of_stability](../Lean/NearCost.lean) give the resulting obstruction and its contrapositive.
3. [Eto.Near.divergence](../Lean/NearCarry.lean) strengthens this to a whole interval. For some $\delta>0$, for **every** $L\ge0$ and $\epsilon>0$, and at **every sufficiently large** $q$, there is one list of $r\le e^{\epsilon q}$ binary images and integral arrays
$$
                R_0,R_1,\ldots,R_N,\qquad N=2^{Lq}.
$$
They satisfy all four requirements below.

| Property | Exact requirement |
|---|---|
| Origin | $R_0=0$ |
| Size | $\lvert R_k(j)\rvert\le\sum_i\lvert A_i(j)\rvert$ for every entry and index |
| Addition | If $m+n\le N$, then $R_m+R_n-R_{m+n}$ is a sum of a subset of the common list |
| Pairwise cost | If $m\ne n$, then $c_q(R_m-R_n)>e^{\delta q}$ |

For the expensive point $x$ in step 2 choose its approximating coefficients $f_i$ and set
$$
                  R_m=mx-\sum_i\lfloor m f_i\rfloor A_i .
$$
The fractional parts and the strict accuracy bound give the size estimate. The difference of floors in the addition rule is zero or one, including for negative $f_i$. Finally $R_m-R_n$ and a rational combination of the same list recover $(m-n)x$ exactly. A cheap difference would therefore recover $x$ cheaply. The proof takes a smaller exponent $\delta$ to absorb the list length.

## The unresolved implication

Ruling out these intervals for every fixed supply and output format would prove the requested converse. The interval theorem is a **necessary** condition for separation. Producing an interval alone would still leave the problem of recovering powers of one fixed rational demand at all requested accuracies. Even the two-point equivalence does not let one replace the two close integral arrays by cheap exact images without another argument. No result here proves that the high or low error can always be discarded for a fixed pair.
