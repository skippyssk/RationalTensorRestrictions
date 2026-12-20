# A fixed catalogue can attain cost one and resist every one-site repair

A three-site counterexample to a proposed proof strategy · 20 December 2026

**The tensors have an ordinary restriction.** They do not separate the two orders. The obstruction applies to a particular family of catalogues. An exact transformation exists as soon as the catalogue can be redesigned. This distinction is essential in [Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18).

## What was proved and what was checked

* [Shift.lean](../Lean/Shift.lean) is a standalone Mathlib proof. `Eto.Rows.mixed_impossible` rules out arbitrary sums of single-site changes in the shifted diagonal model below. The changed site can vary term by term. `Eto.Rows.chain_blind` proves the integer annihilator estimate in that model. `Eto.Rows.two_sites` gives an exact two-site repair when the difference of the two selected first shifts has order two. These statements use an abstract finite abelian group and three injectivity hypotheses on the shift labels.
* The following realization by tensor powers and the radix construction are **paper arguments**. The link from the entry formulas in this example to the generic row theorems has not been encoded in Lean.
* [Example.py](Example.py) checks that link on finite inputs. It enumerates allowed source entries, computes the coefficients of arbitrary changes and tests the radix identities using Python integers. See [results](Example.txt) and the [verification record](../Verification.md).

## The original tensors

Use addition over the binary vector spaces just for labels. Coefficients are rational. Let $c_1=0,c_2=e_1,c_3=e_2$ in $V=\mathbb F_2^3$. With ket notation for standard basis tensors, take
$$
 u=\sum_{x\in V}\big(2|x,x,x\rangle-|x,x+c_2,x+c_3\rangle\big),\qquad
 t=|0,0,0\rangle+|1,1,1\rangle .
$$
The supply has format $8\times8\times8$. There is an immediate exact transformation. At each site $i$ retain just the two labels $c_i+b e_3$, sending them to $b=0,1$. Every positive term disappears since the three permitted cosets are disjoint. The two surviving negative terms give $-t$. Change the sign at the first site. This gives an independent check on the logical scope of the example.

## A different catalogue

Fix $q\ge2$ and identify the output words with $G=\mathbb F_2^q$. Pick an invertible binary linear map $B$ with $B-I$ also invertible. On pairs of bits use $(a,b)\mapsto(b,a+b)$. For odd $q$, first use $(a,b,c)\mapsto(c,a+c,b)$ on three bits and pair the rest. The zero vector is the only fixed vector in each block.

Set $D=\min(q^2,2^q-1)$. For $0\le j\le D$ let $a_j$ be the $q$-bit representation of $j$ and let $b_j=B a_j$. Each of the three maps $j\mapsto a_j,b_j,b_j-a_j$ is injective. Define
$$
 U_j=\sum_{x\in G}|x,x+a_j,x+b_j\rangle,\qquad A_j=2U_j-U_{j+1}\quad(0\le j<D).
$$
Then $U_0=t^{\otimes q}$. The $U_j$ have disjoint supports. Any two coordinates of an entry in their union determine the label $j$ and the remaining coordinate.

Each $A_j$, up to the common sign $(-1)^{q-1}$, is a **single binary product image of $u^{\otimes q}$**. Here are the matrices.

1. On the first copy retain $\langle e_1,e_2\rangle$ at every site. Read the first two bits.
2. On each of the next $q-2$ copies at site $i$, retain $c_i+\langle e_3\rangle$ and read its $e_3$-bit. On the last copy retain only $c_i$ and read no bits. A word failing any of these tests goes to zero.
3. The retained words at each site are in bijection with $G$. Apply the same invertible binary linear map $F_j$ to those $q$ bits, then translate at the three sites by $0,a_j,b_j$, respectively. Choose the first two columns of $F_j$ to be $h=a_j+a_{j+1}$ and $Bh=b_j+b_{j+1}$. They are different and nonzero, so they extend to a basis.

At the first copy the positive terms contribute the unshifted pattern and the negative terms contribute the next shift. On the suffix only negative terms survive. Crucially, keeping the prescribed alphabets at **any two** sites already forces membership at the third. On the first copy this follows from translation inside the same plane. On every subsequent copy the retained cosets at two different sites are disjoint, ruling out the positive branch, and the negative branch forces a common value after subtracting $c_i$. Thus a completely new matrix at the third site sees no additional contributing inputs. On the accepted words it is the original bijection followed by an arbitrary output matrix.

## Why one-site modifications cannot work

Define a linear functional
$$
 \Lambda(W)=\sum_{j=0}^D2^j\sum_{x\in G} W(x,x+a_j,x+b_j).
$$
For any matrix $M$ acting on any one site $i$, the two unchanged coordinates determine the original label and the original changed coordinate. Therefore
$$
 \Lambda(M_i U_j)=2^j\operatorname{tr}(M).
$$
Consequently $\Lambda(M_i A_j)=0$ for every choice of $M,i,j$. Yet $\Lambda(U_0)=|G|>0$. This obstruction survives any finite sum, with arbitrary rational weights and a different changed site per term. In the Lean source, `changeAt` writes out the three possible one-site actions in coordinates. `edit` applies them to $2U_j-U_{j+1}$. Repeating an index or choosing zero matrices allows arbitrary mixtures.

An integer array $E$ orthogonal to the entire catalogue satisfies $\langle E,U_D\rangle=2^D\langle E,U_0\rangle$. If $\|E\|_\infty\le2^m$ and $2^{q+m}<2^D$, integrality forces $\langle E,U_0\rangle=0$. For each fixed linear height exponent this holds eventually. Also $D\le q^2$ is eventually within every catalogue budget $2^{\lfloor q/r\rfloor}$.

## Two simultaneous changes are enough here

For two distinct shifts $i,j$, take $h=a_j-a_i$. Translation by $h$ is a fixed-point-free involution. On each two-element orbit assign opposite signs to define $f$, and let $g(y)=f(y-a_i)$. Then $f(x)g(y)$ is $1$ on $U_i$ and $-1$ on $U_j$. Consequently
$$
 (2U_i-U_j)+(\operatorname{diag} f\otimes\operatorname{diag} g\otimes I)(2U_i-U_j)=4 U_i.
$$
Taking $i=0,j=1$ recovers the demand using two images of the original supply. This second derivation works directly with the catalogue by changing two local factors simultaneously. The proof in `two_sites` writes the signs using an ordering of the finite group.

## Attaining equality with many genuinely small lifts

Fix integers $k\ge1$ and $n=2^a$. Set $H=kq$, $P=2^H$, $L=kn$. Take $q$ large enough that $H(n-1)\le D$. For **every** $1\le R\le P^n$, write $R=\sum_{i=0}^{n-1}d_iP^i$ with $0\le d_i<P$ except that the last digit may be $P$. This includes $R=P^n$.

Use exactly $n$ lifts
$$
 V=\sum_{i=0}^{n-1}d_i U_{Hi},
 \qquad W_i=P U_{Hi}-U_{H(i+1)}\quad(0\le i<n-1).
$$
All entries have magnitude at most $P$ by disjointness. Each $W_i$ is a telescoping integer combination of the catalogue. In the quotient by its integral span, $U_j=2^jU_0$. Hence $V\equiv R U_0$ in that quotient. In particular, modulo $R$, $V$ belongs to the catalogue span. Using the relations $W_i$ successively gives $R U_0$ as an integer combination of **these same lifts**. Division by $R$ is legitimate over the rationals. Restricting all lifts to one output row gives the required row reconstruction at any chosen site.

This attains $k\,2^a/L=1$ with no denominator adjustment, for arbitrarily large $a$ and $k$ above the fixed minimum in the main theorem. The ratio $L/(1+k)$ can also be arbitrarily large. For this prescribed catalogue a fixed strict saving for all sufficiently large lengths would force exact row recovery by the proof of [below_span](../Lean/RowThreshold.lean). The functional above rules that out. The example defeats any argument that extracts a strict saving solely by modifying one local factor at a time in the given terms. It leaves open the use of a new catalogue or simultaneous changes at more sites.
