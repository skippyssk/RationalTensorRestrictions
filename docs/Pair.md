# Removing the extra alternative for a pair of sites

The notation and the second formulation of exact comparison are from [Eto, §§2 and 4](https://hexagonmath.org/pdf/2612.04265v1#page=18). The actual weighted relation is from [the Sernau repository](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean). The right side is a set of alternatives. The number $1$ is a logarithmic cost.

## The exact statement

Take finite nonempty target alphabets with a chosen base tuple, distinct sites $p,q$, a finite alphabet $D$, and surjections $f:I_p\to D$, $g:I_q\to D$. Define
$$
 X(x)={\bf 1}_{f(x_p)=g(x_q)}.
$$
Any other site contributes a fixed all-ones vector. Alphabets, including those on the supply, may vary by site. For every rational supply $Y$ on these sites, [Eto.pair_exact](../Lean/PairRational.lean) proves
$$
 X\preceq_M Y\quad\Longrightarrow\quad X\lesssim Y.
$$
The conclusion has exact equality, rational maps at each site and at most $e^{\epsilon n}$ terms for every $\epsilon>0$ and all sufficiently large $n$. It has no height condition on those exact maps. In the native finite nonempty formats, [Tensor.Arrays.pair_iff](../Lean/NativePair.lean) proves
$$
 (X,0)\preceq\{(X,1),(Y,0)\}
 \quad\Longleftrightarrow\quad
 (X,0)\preceq\{(Y,0)\}.
$$
The native theorem uses tensors over the ring of integers of $\mathbb Q$ and a hypothesis identifying the rational coordinates of $X$. The supply may be entangled across every site. A base tuple is used to evaluate the spectator sites. The code imposes no assumptions of positivity, invertibility or nonvanishing on $Y$.

## How the extraction works

1. **Expose a diagonal.** Fix right inverses of $f,g$ and a spectator coordinate. At power $n$ the resulting slice of $X^{\otimes n}$ is the identity indexed by $D^n$. [PairCore.lean](../Lean/PairCore.lean) checks this for different alphabets and repeated labels.
2. **Clear a common denominator.** Request precision $c=|D|+1$ and half the allowed copy rate. First take integer representatives. Multiply each local dyadic matrix by a sufficiently large common power of two. Absorb the inverse powers into one rational scalar $\alpha$. The slice of the joint approximant has the form $\alpha G$, with $G$ integral and $|G_{ij}|\le 2^{Hn}$ for a fixed $H$. The scalar is common to all summands. See [IntegralPower](../Lean/IntegralPower.lean) and [CommonPower](../Lean/CommonPower.lean).
3. **Test with signs.** A row $v\in\{-1,0,1\}^{D^n}$ annihilating $G$ annihilates $\alpha G$. In each column the signed sum of the low errors is bounded by $|D|^n2^{-cn}<1$. It is integral because the target sum and high-error sum are integers. Hence it vanishes. The signed target sum has magnitude at most one and is divisible by $2^{cn}$, so it too vanishes. This target sum is just the corresponding entry of $v$. Thus $v=0$. See [Detection](../Lean/Detection.lean) and [DiagTest](../Lean/DiagTest.lean).
4. **Bound the rank.** Put $m=|D|^n$ and let $r$ be the rational rank of $G$. Choose $r$ linearly independent columns spanning all columns. The $2^m$ Boolean rows give distinct images on these columns, since a collision gives a nonzero sign annihilator. There are at most $(2m2^{Hn}+1)^r$ such images. Therefore $m\le Lr$ with $L=(|D|+H)n+2$. The [cube counting lemma](../Lean/Cube.lean) also works when the column set is empty.
5. **Recover the identity exactly.** A rational dual to the selected columns produces an identity on their index set. Inject the $m$ labels into $L$ copies of that set. Pull the identities back. [MatrixExtract.lean](../Lean/MatrixExtract.lean) obtains
$$
 {\bf 1}_{x=y}=\sum_{\ell=1}^{L}\sum_{i,j} A_\ell(x,i)B_\ell(y,j)G(i,j).
$$
6. **Return to the full supply.** Compose $A_\ell,B_\ell$ with the original maps at $p,q$, leaving spectator maps evaluated at the chosen fixed coordinates. Replicate labels via $f$ and $g$. [PairExact.lean](../Lean/PairExact.lean) distributes the sums and products and recovers the full tensor exactly. A linear factor $L$ times $e^{\epsilon n/2}$ fits inside $e^{\epsilon n}$ eventually. Rescaling one site removes the initial clearing of $Y$. The native bridge identifies exact restriction with the bare singleton via [Ordinary.lean](../Lean/Ordinary.lean).

## How far this extends

[Extension.lean](../Lean/Extension.lean) proves deletion whenever the demand is **ordinary asymptotically interchangeable** with such a pair. The hypotheses are two conversions between fixed demands, independent of $Y$. To see why this includes a rational matrix tensored with nonzero spectator vectors, write a rank factorization $M=AB$ of rank $r>0$. The columns of $A$ and rows of $B$ are independent. Their left and right inverses recover the $r$-dimensional identity. Map each spectator vector to the one-dimensional unit by a rational row and map the unit back to that vector. This gives the two conversions in one copy. The abstract interchangeability result is checked in Lean. This final application of rank factorization is a paper argument.

## Why the overhead matters

For every precision $b$ the rank-one matrix
$$
 \begin{pmatrix}1\\ 2^b\end{pmatrix}
 \begin{pmatrix}1&2^{-b}\end{pmatrix}
 =
 \begin{pmatrix}1&2^{-b}\\2^b&1\end{pmatrix}
$$
passes the two-error test for the $2$-dimensional identity at a single length. One off-diagonal entry is high and the other is low. The identity has rank two. [Eto.Example.single_length](../Lean/Extension.lean) verifies both assertions. This is a warning against removing the errors from a single witness while keeping its term budget. It does not give an asymptotic separation.

A quantitative refinement on paper follows by a determinant estimate. Compare [the matrix bounds in Arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L472). Assume $H\ge0$ and $cn$ is a positive integer. If $I_m=F+2^{cn}Z+E$ with $Z$ integral, $\|E\|_{\max}\le2^{-cn}$, $\|F\|_{\max}\le2^{Hn}$, and $m=d^n$ for $d\ge 1$, then $I_m-2^{cn}Z$ has nonzero integer determinant. Expand $\det(F+E)$ by columns. At most $r=\operatorname{rank}F$ of the selected columns may come from $F$ in a nonzero term. Hadamard's bound and the $2^m$ possible choices yield
$$
  1\le 2^m m^{m/2} 2^{Hnr-cn(m-r)},\qquad
  \frac r m\ge\frac{c-\tfrac12\log_2 d-1/n}{H+c}.
$$
This gives a constant copy factor when the numerator stays positive. The checked proof uses the simpler linear factor, which suffices for the order.

For a demand with three or more interacting sites, arbitrary changes of basis on a grouped set of sites can mix those sites. Only separate site maps are allowed in the exact relation. This is the obstruction to repeating Step 5 after flattening a general demand.
