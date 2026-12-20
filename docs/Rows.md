# When does a modular comparison give new local matrices?

[Research guide](../README.md) · Question 4.7 · 20 December 2026

**[Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) remains open in this work.** The main Lean result isolates a strict inequality. An example explains why changing only one matrix in each existing product image cannot always obtain it.

For the modular order we can reconstruct the demand from lists of small integer arrays at a normalized cost arbitrarily close to one from above. If we can get the cost strictly below one once per requested rate, even with a new catalogue and a fixed denominator for each output row, we get the ordinary order. The example attains equality for one catalogue while resisting every mixture of one-site changes. Two simultaneous changes solve that example.

Start with [RowBoundary.lean](../Lean/RowBoundary.lean), especially `Eto.Rows.boundary_gap` and `price_one`. The [verification record](../Verification.md) describes the 109 core declarations, the three separate example theorems, the inputs and the checks. The [formal sources](../Lean/PartialResults.lean) include all preceding steps. [The three-site example](Example.md) separates the failed method from the open question.

## Exactly what is being compared

Use integral representatives $t$ for the demand and $u$ for the supply. Rational tensors can be put in this form by separately clearing denominators, using scalar invariance of the two orders. The new statements compare the rational casts of those representatives. The sites and their local alphabets are finite and nonempty. Fix **any one** site $p$. Write $t^q,u^q$ for the tensor powers grouped into words at each site. The hypotheses and conclusions are pointwise for these tensors. No additional entropy, geometry, rank or overlap hypothesis is imposed.

Choose a positive integer $r$ controlling catalogue size. At length $q$ make at most $2^{\lfloor q/r\rfloor}$ product images of $u^q$ in the format of $t^q$ using binary matrices on entire words. For each image $w$, leave its matrices at sites other than $p$ fixed and expose **all** input words $j$ at $p$. This gives columns $A_{w,j}$ on the remaining sites. Write $T_v$ for the row of $t^q$ at output word $v$ of site $p$. See [RowSite](../Lean/RowSite.lean).

Fix integers $k,L,a$ with
$$
 k\ge 1+\mathrm{rate}(u)+\mathrm{rate}(t),\qquad L>1+|J_p|,\qquad a\ge0 .
$$
Here $J_p$ is the single-copy input alphabet and the rates are the imported integral mass bounds. The three parameters are chosen **before** $q$. At each large enough $q$, a catalogue must work simultaneously for all rows and all integers $1\le R\le 2^{Lq}$.

* For each $v,R$, choose at most $2^a$ integral arrays $V_h$ on the remaining sites. Each entry has absolute value at most $2^{kq}$.
* Require $T_v\in\operatorname{span}_{\mathbb Q}\{V_h\}$ exactly. The rational coefficients and the lists can vary freely between rows and moduli.
* In the **bare** test each $V_h$ must be congruent modulo $R$ to an integral combination of the columns $A_{w,j}$.
* In the **adjusted** test the congruence concerns $s_v V_h$, where $s_v$ is a nonzero integer fixed for the entire row before choosing $R$. Its bound is stated below. The exact rational reconstruction still uses $V_h$.

Define the normalized list cost $C=k\,2^a/L$. This is a ratio for this construction. The argument relates it to the two orders through Lean equivalences. It does not assume it equals the original weighted cost on individual transformations.

| Lean result | Exact condition |
|---|---|
| [dyadic_iff_boundary](../Lean/RowBoundary.lean) | $t\preceq_M u$ iff for every $r>0,T>0$, some $L,k,a$ give $T(1+k)\le L$ and $C<1+1/T$, with the bare test succeeding at all sufficiently large $q$. Lean also includes the redundant case $T=0$. |
| [exact_iff_below](../Lean/RowThreshold.lean) | $t\preceq u$ iff for every $r>0$, some $L,k,a$ give $C<1$, with the adjusted test succeeding at all sufficiently large $q$. |
| [price_one](../Lean/RowBoundary.lean) | A separating pair is exactly a pair satisfying the first line and admitting a fixed $r>0$ for which every eventually successful adjusted test has $C\ge1$. |

The missing implication is **Boundary → Below**. The two lines need not use the same catalogue. Even if the first holds, no strict improvement has been proved for every pair, and no pair satisfying the last line is known here. In particular, convergence of a sequence of costs to one does not give the needed strict inequality.

## How the local transformations are built

If every row is in the rational span of the exposed columns, take the coefficients $B_w(v,j)$ as a new local matrix for each $w$. Then
$$
 t^q(v,x)=\sum_{w,j} B_w(v,j)A_{w,j}(x).
$$
This is the [rational_rows](../Lean/RowGap.lean) construction. The other matrices are kept fixed and no extra product images are charged. The proof of [below_span](../Lean/RowThreshold.lean) forces this row inclusion for all sufficiently large $q$ under the strict inequality. Conversely, [RowStack](../Lean/RowStack.lean) stacks arbitrary modular row lists by giving the free site an intermediate label for the output word and the list member. The number of original production maps stays fixed. This proves the reverse modular implication via the congruence criterion of the preceding package.

There is also a criterion using a separately chosen set of primes for each row. See [many_iff](../Lean/RowPrimes.lean) and [row_gap](../Lean/RowOrders.lean). A fixed row outside the rational span forces one integer to account for all its successful large primes, even when the lists vary.

## The two estimates

**Constructing lists.** The Fourier estimate, integer rounding and [carry bound](../Lean/RowCarry.lean) give whole arrays $v,z$ and integers $0\le b_w<2^m$ with
$$
 R t^q = v+2^m z+\sum_w b_w A_w,\qquad
 m=(1+|\mathrm{Entry}(I)|+\mathrm{rate}(t)+\mathrm{rate}(u)+L)q.
$$
Here $A_w$ denotes the full product image. Both $v,z$ are small and each reduces into the image span modulo $R$. Split every $b_w$ into $n$ digits of $Kq$ bits whenever $n K q\ge m$. Group equal digit positions across all images. These $n$ arrays and the two remainders give $n+2$ lifts of height at most $2^{(K+1+\mathrm{rate}(u))q}$. The same catalogue works for every digit width. This is [linear_window](../Lean/RowSlope.lean). The proof of `choose_price` picks $n=2^a-2$, then accounts for all constant costs to get the first line of the table. Reducing the displayed identity directly modulo $R$ annihilates its left side.

**Forcing ordinary span.** Put $b=\lfloor q/r\rfloor+|J_p|q+1$, $d=|\mathrm{Entry}(I)|q$, $h=kq$ and $D(b,d,h)=(b+d+2h)2^b$. The adjusted test permits $0<|s_v|\le 2^{D(b,d,h)}$. This includes the denominator obtained from the Gram matrix of independent catalogue columns for an exact row. A separate [square minor](../Lean/RowPivot.lean) of each lift list clears its rational dependence with a denominator of size at most $2^F$, $F=(a+h)2^a$. The absence of the ambient dimension in $F$ is important.

If a row is outside the rational span, a nonzero augmented Gram determinant bounds a common exception integer. The denominators for the different lists divide $(2^F)!$. Absorbing the fixed multiplier into the exception integer, [weighted_mass](../Lean/RowScale.lean) proves that success through $N$ forces
$$
 2^N\le (N+1)2^{\,2F2^F+D(b+2,d,h)} .
$$
This follows from divisibility by the least common multiple up to $N$. At $N=2^{Lq}$ the [growth comparison](../Lean/RowCost.lean) contradicts this inequality for all sufficiently large $q$ if $L>1+|J_p|$ and $L>k\,2^a$. No asymptotic estimate is left as an assumption in the Lean proof.

## Scope of the example

[Shift.lean](../Lean/Shift.lean) proves that mixing arbitrary one-site replacements, even with no bound on the number of terms, can still fail for a fixed family of shifted diagonal tensors. Two simultaneous site signs recover the target exactly. The [example guide](Example.md) supplies a paper realization as binary maps of one fixed three-site supply and a list construction at exactly $C=1$. The realization and list construction also have finite [Python checks](Example.py). The formalized part is identified separately there. A general proof still has to exploit the freedom to reorganize local transformations beyond this one-site strategy, or another argument entirely.
