# Rational tensor restrictions

**Partial results on Tokuhiro Eto’s Question 4.7 · Research pre-release v0.1.0 · 20 December 2026**

[Row criterion](docs/Rows.md) · [Formal reduction](Lean/RowBoundary.lean) · [Three-site example](docs/Example.md) · [Theorem guide](docs/Guide.md) · [Verification](Verification.md)

**The general question remains open here.** For rational tensors on at least three sites, does every modular comparison give an exact asymptotic restriction? This repository proves several cases, gives equivalent formulations of the missing implication, and identifies one obstruction to an attempted proof. It contains neither a general proof nor a separating pair.

In [Eto v1, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18), the demand $X$ and supply $Y$ have the same set of sites. The local alphabet sizes may differ. Both orders allow subexponentially many products of local maps on tensor powers. The modular order permits a highly divisible error and a very small real error, with height bounds on the maps. Ordinary asymptotic restriction requires exact equality over the rationals. The known implication goes from exact to modular.

The separate [Appendix B.2 paper and formalization](https://github.com/skippyssk/BlockedTensorComparison/releases/tag/v1.0.0) identify the modular and blocked orders. Both retain the errors.

## Where the general case stands

Fix a site and use integral representatives. At a given power, expose all input columns at that site while keeping the other site matrices fixed. Try to reconstruct each target row from lists of small integer arrays satisfying congruences against these columns. Write

$$
C=\frac{k\,2^a}{L}
$$

where $2^a$ bounds list length, $k$ controls entry height and $L$ controls the range of moduli. The [precise row tests](docs/Rows.md) specify the order of choices and all bounds.

* **Modular comparison** is equivalent to passing the bare row tests for every catalogue rate and every positive integer $T$, with parameters satisfying $T(1+k)\le L$ and $C<1+1/T$.
* **Exact asymptotic restriction** is equivalent to passing adjusted row tests at some $C<1$ for each catalogue rate. Each row can have a bounded multiplier fixed before the modulus is chosen, and the catalogue may be redesigned.

The distinction matters. Approaching one does not imply a strict saving. [`Eto.Rows.boundary_gap`](Lean/RowBoundary.lean) proves that the missing implication is equivalent to `Boundary → Below` for a fixed pair. [`price_one`](Lean/RowBoundary.lean) describes what a counterexample would have to satisfy for **all** eligible catalogues at some rate.

The [three-site example](docs/Example.md) illustrates the difficulty. A prescribed catalogue resists arbitrary sums of changes to one site per term. Coordinating changes at two sites succeeds. The pair itself has an exact restriction. [Shift.lean](Lean/Shift.lean) proves the abstract obstruction and repair. The example guide distinguishes those theorems from its mathematical realization and [finite checks](docs/Example.txt).

## Cases with an answer

| Hypothesis | What follows | Formal source |
|---|---|---|
| Demand is a shared diagonal label on two sites, with spectators | Exact and modular agree for arbitrary supply | [Pair proof](docs/Pair.md) · [Lean](Lean/PairRational.lean) |
| Supply consists of identity wires on a tree | The cut rank inequalities characterize even a single exact restriction | [Tree](Lean/Tree.lean) · [Envelope](Lean/Envelope.lean) |
| A supply meets the specified saturation condition on its tree cuts | The two orders agree | [Saturation](Lean/Saturation.lean) |
| A uniform cycle supplies a diagonal demand of size $d$ with $q$ labels per edge | Both asymptotic tests hold exactly when $d\le q^2$ | [RingResult](Lean/RingResult.lean) |
| Some demand flattening has rank equal to the product of the other singleton ranks | Equivalence for arbitrary rational supply on nonempty alphabets | [DemandTheorem](Lean/DemandTheorem.lean) |

The [theorem guide](docs/Guide.md) also links the equivalent permutation, rounding, lift and prime tests to the Lean declarations. No hypothesis of the special cases is imposed in the general row reduction.

## Reproduce

For a quick offline consistency check run [CheckRelease.py](CheckRelease.py) with Python 3.10+. It matches the recorded reports to the sources. See the [printed statements](KernelStatements.txt) and [verification record](Verification.md).

For a full replay use Python 3.10+, Git and Elan. From the root, with a fresh directory for the output, run

~~~sh
python Verify.py --build ../restriction-check --jobs 4
python docs/Example.py
~~~

The first command obtains the pinned Sernau development and its Mathlib dependencies, builds the combined sources, checks the axiom reports and replays each project module with Lean. The [verification guide](Verification.md) describes using an existing checkout, comparing the OpenAI files with Git and running four additional checks on a single export. The build can take substantial time and disk space.

## Credits and citation

David Gehring, project lead and responsible maintainer. *Rational tensor restrictions. Partial results on Eto’s Question 4.7*. [Version 0.1.0](https://github.com/skippyssk/RationalTensorRestrictions/releases/tag/v0.1.0), 20 December 2026.

OpenAI Codex, including the collaborating Astra session and delegated agents, produced the proof development and exposition under the project lead’s direction. See [attribution](Attribution.md), [NOTICE](NOTICE) and the [Apache 2.0 license](LICENSE). The formal checks concern the encoded statements. Assessment of their mathematical interpretation remains a separate task.
