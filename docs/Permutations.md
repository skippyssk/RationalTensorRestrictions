# A permutation criterion for both rational tensor orders

[Research guide](../README.md) · Question 4.7 · 20 December 2026

**[Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) remains unresolved.** There are now two exact characterizations on the same permutation groups. They involve only the fixed entries of the two tensors, permutations and integer linear equations. In particular the bounded tests below are **sufficient** for modular comparison. The sufficiency proof constructs new local maps from the original supply.

The [main theorem file](../Lean/BandTheorem.lean) links the criterion to arbitrary rational pairs, including the log-cost-one option in the native formalization. The [combined module](../Lean/PermResults.lean) lists the verified theorem names. See [verification](../Verification.md) for the scope of the checks.

## The test

Let $P$ be the set of sites. The results use finite nonempty sites and finite nonempty alphabets at each site. They apply in particular when $|P|\ge3$. Use integral representatives $t,u$ of the rational demand and supply, clearing each denominator separately by a nonzero scalar. Let $m$ be the number of entries of $t$. For a positive block size $q$ take an integer $d$ in the range
$$
                         m^q\le d\le 2^{(m+2)q}.
$$
Let $H=(S_d)^P$. For one tensor $v$ and a list $x$ of $d$ coordinates of that tensor, define a function on $H$ by
$$
       b_{v,x}(\sigma)=\prod_{i=1}^{d}v\big((x_{\sigma_p(i),p})_{p\in P}\big).
$$
Use all pointwise products of $q$ such functions with independent choices of the list at each position. Write $A_v^q$ for their rational span. There are no unknown matrices in this definition.

Fix a positive integer $r$. Call a coloring $c$ of the $d$ positions admissible if deleting at most $\lfloor d/r\rfloor$ positions leaves at most $2^{\lfloor q/r\rfloor}$ distinct colors. The color set can be any finite set. For each such $c$ and any list $b=(b_p)_{p\in P}$ of site colorings, use the indicator of
$$
             c\circ \sigma_p^{-1}=b_p\qquad\text{for all }p .
$$
Write $C$ for the span of the indicators. A **witness** is an integer function $g$ on $H$ orthogonal to every product in $A_u^q C$, with a nonzero pairing against some function in $A_t^q$. The pairing sums the pointwise product over $H$. The Lean [definitions](../Lean/Transport.lean) state the generator tests directly. The span terminology here follows by linearity.

| Comparison | Requirement |
|---|---|
| Modular $t\preceq_M u$ | For every fixed $r\ge1$ and integer $a\ge0$, for all sufficiently large $q$ and every $d$ in the range, **every witness** has some value of absolute size greater than $2^{a q d}$. |
| Ordinary $t\preceq u$ | For every fixed $r\ge1$, for all sufficiently large $q$ and every $d$ in the range, there is **no witness**. Equivalently $A_t^q\subseteq A_u^q C$, since a rational separator can be cleared to an integer one. |

The first threshold in $q$ may depend on $r,a,t,u$. The two criteria are [BoundedBand and FullBand](../Lean/WindowFront.lean). The finite range is convenient for constructing local transformations at **every** large length.

## How the converse constructs the maps

1. A witness $g$ tests a fixed demand list by summing its weights onto the corresponding permuted output coordinates. [Transport](../Lean/Transport.lean) expands a word of maps by input coordinates. The factor from the matrices only depends on how its labels were transported. [Push](../Lean/Push.lean) bounds the cost of summing the weights by $\log_2 |H|\le |P|(m+2)qd$. The previous aligned tests therefore rule out short witnesses. For exact restriction the same argument works at every height.
2. In the other direction, start with any small test on the $d$ output blocks. A nonzero value on the repeated demand gives a choice of output list on which its permutation sum is nonzero. [SelectRow](../Lean/SelectRow.lean) builds local integer matrices by adding elementary matrices at the requested input and output labels. [Polarize](../Lean/Polarize.lean) expands the sums and [extracts](../Lean/Mobius.lean) precisely the terms in which each site uses every slot label once. If the test killed every admissible word of these maps, its restriction to the permuted list would be a witness. The [matrix entries needed](../Lean/SmallLetters.lean) lie between zero and $d$.
3. The matrices in this argument may depend on the test. To obtain a common family, [sum over reorderings](../Lean/PacketSpan.lean) and keep a basis of the resulting symmetric arrays. Their dimension is at most $4^d$ because the block has at most $d$ coordinates. Symmetrizing a test costs at most $d!$ in coefficient size, covered by an increase in $a$. [WordFamily](../Lean/WordFamily.lean) bounds the distinct orderings by tightening the coloring budget first.
4. Multiply matrices along each physical site across the $d$ blocks. [Binary expansion](../Lean/Digits.lean) replaces each whole matrix by bit planes and [FiniteWindow](../Lean/FiniteWindow.lean) proves that the new list passes every requested short test. A [suffix](../Lean/TailFamily.lean) shorter than $q$ uses one extra choice per possible output suffix, using a supported input when available. The proof also treats zero supply.
5. [Window](../Lean/Window.lean) chooses $q,d$ for each sufficiently large length $n=dq+b$, $0\le b<q$. For a requested copy rate, [WindowRate](../Lean/WindowRate.lean) picks an intermediate integer $s>0$ so the total count
$$
          4^d\,2^{\lfloor q/s\rfloor d}
          ((m+2)qd+1)^{|P|}\,m^b
$$
fits the rate. The prior short-mask theorem now gives the dyadic two-error comparison. The ordinary implication uses the earlier all-height packet proof and already follows at $d=m^q$ infinitely often for each $r$.

## The remaining problem

[Eto.PermTest.q47_iff_upgrade](../Lean/BandTheorem.lean) says the universal assertion for these alphabets is equivalent to `Upgrade`. This still requires proving `BoundedBand t u → FullBand t u` for every fixed pair. The theorem `Tensor.Arrays.deletion_iff_permutation_upgrade` makes the same reduction for the native order. Neither theorem supplies an inhabitant of `Upgrade`.

There is now also a sufficient criterion for a **negative** answer. By `Eto.PermTest.separating_pair` a fixed pair would suffice if it passes the bounded tests above for every rate, and for one fixed $r$ there are arbitrarily large $q$ admitting a degree in the interval and a witness. Tall witnesses alone do not satisfy the first condition. In particular the same $t,u$ must survive the entire sequence of tests.
