# When does a modular tensor comparison become exact?

[Research guide](../README.md) · Question 4.7 · 20 December 2026

**[Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) remains unresolved.** The new Lean proofs identify a precise size condition on a collection of integer arrays. They also give a lower bound that applies to every possible collection for any separating pair.

The main results are [pool_gap and pool_divergence](../Lean/PoolOrder.lean). [RealLiftResults.lean](../Lean/RealLiftResults.lean) imports all the source modules. The pool argument builds on the [rounded arrays](Rounded.md). See the [verification record](../Verification.md).

## A single test for both orders

Take integral representatives $t,u$ for two rational tensors, clearing their denominators separately. The sets of sites and the individual alphabets are finite and nonempty. Write $t^q,u^q$ for tensor powers, with the $q$ indices grouped at each site. A product map uses an independent matrix at each site, acting on its entire word. Fix $r>0$ and $N\ge1$.

* Make a catalogue of $c\le 2^{\lfloor q/r\rfloor}$ arrays $A_i$. Each is an image of $u^q$ in the format of $t^q$, under binary product maps. Binary refers to matrix entries in $\{0,1\}$.
* Make a finite pool of integer arrays $V_j$ of that same format, with $|V_j(x)|\le\sum_i|A_i(x)|$ at every entry.
* For **each** integer $1\le R\le N$, select any list from the pool. Each selected array must agree entrywise modulo $R$ with a single integer linear combination of the $A_i$. Recover $t^q$ exactly by taking an arbitrary real linear combination of the selected arrays and applying one real product map to it. The list, the integer coefficients and the whole decoding operation can depend on $R$.

See the [definitions](../Lean/Pool.lean) and [two equivalences](../Lean/PoolOrder.lean). In both lines take $N=2^{Lq}$.

| Order | Necessary and sufficient condition |
|---|---|
| Modular $t\preceq_M u$ | For every $r>0,L\ge0$, this succeeds at every sufficiently large $q$. |
| Ordinary $t\preceq u$ | For every $r>0$, there is an $s\ge0$ such that for every $L\ge0$, it succeeds at every sufficiently large $q$ with at most $2^{sq}$ pool members. |

The parameters are integers. The starting length may depend on $L$. The exponent $s$ must be independent of $L$. All data can be redesigned between the two lines. The second line even permits $s=1$ whenever it holds. In the native weighted formulation of the earlier work the missing implication is precisely the removal of the log-cost-one option.

## The cost if a separating pair exists

For such a pair Lean proves that there would be a fixed $r>0$ for which, for each $L$ and all sufficiently large $q$, a pool exists at $2^{Lq}$. At those lengths **every** pool of size at most $k$ for **any** range $N$ would satisfy
$$
   N-\log_2(N+1)\ \le\ k\,2^a\big(a+(m+2(1+\mathrm{rate}(u)))q\big),
   \quad a=1+\lfloor q/r\rfloor.
$$
Here $m$ is the number of entries of $t$ and `rate` is the fixed integral size bound from the imported tensor library. The formal statement uses integer powers of two. At $N=2^{Lq}$ this requires about $2^{(L-1/r)q}$ members up to polynomial factors, even after optimizing the catalogue.

[PoolGram](../Lean/PoolGram.lean) and [GoodModulus](../Lean/GoodModulus.lean) prove the arithmetic step. Choose independent columns spanning the catalogue. For each pool member outside their rational span the Gram determinant after adjoining it is a positive integer. Every modulus allowing that member must divide this determinant. If every modulus admits at least one outside member, the product of these determinants is divisible by the least common multiple of $1,\ldots,N$. Its growth forces the bound. Otherwise all selected points at one modulus are already in the ordinary span. The resulting exact real decoder suffices by [LiftOrder](../Lean/LiftOrder.lean) and the prior permutation criterion.

## Why the modular condition gives a pool

The earlier two-point theorem gives $t^q=v+2^h z+\sum_i b_i A_i$ with $v,z$ integral and each within $2^{-Lq}$ of a real combination of the common catalogue. Given one of these approximations $v\approx\sum_i f_i A_i$, form
$$
       E_R=R v-\sum_i\lfloor R f_i\rfloor A_i.
$$
The fractional parts and integrality give the required coordinate bound. The residue of $E_R$ is in the catalogue span modulo $R$. Doing the same for $z$ recovers $R t^q$, after which a real coefficient $1/R$ recovers the demand exactly. See [Remainders](../Lean/Remainders.lean), [ModOrder](../Lean/ModOrder.lean) and [PoolBridge](../Lean/PoolBridge.lean). The multiplier $R$ vanishes modulo $R$, so this construction alone gives no restriction of $t^q$ over the residue ring.

## Free choice of new local transformations

There is a second description with an arbitrary finite intermediate format. In [Via](../Lean/LiftTest.lean) the catalogue consists of at most $2^{\lfloor q/r\rfloor}$ real product images of the original $u^q$. Choose any finite list of integral points $V_j$ and a real combination $Y_j$ of that common catalogue for each point. One product map after a real combination of the points must recover $t^q$ exactly. The next conditions use all $r>0$, all requested $L\ge0$ when applicable, and every sufficiently large $q$.

* [Exact ordinary criterion](../Lean/LiftOrder.lean) requires $V_j=Y_j$.
* [Real modular criterion](../Lean/LiftOrder.lean) allows some $k\ge0$ with $|V_j|\le2^k$ and $|V_j-Y_j|<2^{-L(q+k)}$ entrywise.
* [Congruence criterion](../Lean/ModOrder.lean) allows some $k\ge0$ with $|V_j|\le2^k$, each $Y_j$ integer valued, and a common integer $R\ge2^{L(q+k)}$ dividing all entries of every difference.

For the reverse implications, expand the prior permutation tests across the slots. [Mixed vanishing](../Lean/LiftMix.lean) kills the terms with few errors. In the real case the remaining integer test has magnitude less than one. In the congruence case it is divisible by a power of $R$ larger than its magnitude. [OneLift](../Lean/OneLift.lean) and [OneMod](../Lean/OneMod.lean) also give single-block versions, with the intermediate dimension and error budget made explicit. They use [batching](../Lean/LiftBatch.lean), [modular batching](../Lean/ModBatch.lean) and [shortening](../Lean/Chunks.lean).

The unresolved step is to build a pool whose exponent is independent of $L$ from arbitrary modular comparisons, or to exhibit one fixed rational pair for which the first line holds and the second fails. A construction using a fresh point for each modulus cannot by itself distinguish these possibilities.
