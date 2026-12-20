# Theorem guide

[Overview](../README.md) · [Row reconstruction](Rows.md) · [Verification](../Verification.md)

Throughout, the target is on the left. The weighted formulation includes a copy of the target at logarithmic cost one as an additional option on the right. Removing this option means deriving the singleton comparison. For rational tensors the issue translates to removing both errors from the modular order. The formal statements carry the precise finiteness and nonemptiness hypotheses.

## 1. Start with the orders

* [Coordinates](../Lean/Coordinates.lean) spells out the modular matrix test. [Ordinary](../Lean/Ordinary.lean) and [ExactDef](../Lean/ExactDef.lean) connect exact rational local images to the singleton comparison. [NativeBridge](../Lean/NativeBridge.lean) records the earlier comparison with the weighted relation. [FieldResult](../Lean/FieldResult.lean) handles number-field witnesses for the two-error order.
* [Q47](../Lean/Q47.lean) collects the pair and support statements. The [proof for a pair of sites](Pair.md) explains how a matrix rank bound yields exact asymptotic restriction for a diagonal shared by two sites. [Extension](../Lean/Extension.lean) transfers the result through exact equivalences and gives a warning about testing just one tensor power.
* [EntropyTransfer](../Lean/EntropyTransfer.lean) and [NativeRate](../Lean/NativeRate.lean) give necessary conditions from upper support entropy. These tests alone furnish no general converse. The [metric lemmas](../Lean/WireResults.lean) have their own hypotheses and five-site limitation.

## 2. Check whether a special case applies

A flattening groups a subset of sites on one side of a matrix and its complement on the other. [FlatRank](../Lean/FlatRank.lean) proves that every rational flattening rank is monotone under modular comparison. This gives immediate tests for impossibility. It also gives constructive results when ranks suffice.

* **Supply on a tree.** [Tree](../Lean/Tree.lean) uses the rank bounds on the cuts induced by tree edges to construct local maps. [Saturation](../Lean/Saturation.lean) extends this to supplies whose singleton ranks meet the stated tree conditions. See [Results](../Lean/Results.lean) for the overlap results, and [Triangle](../Lean/Triangle.lean) for the limits of the entropy argument.
* **Uniform cycle.** [RingResult](../Lean/RingResult.lean) proves the sharp asymptotic threshold for supplying a diagonal. At the threshold the triangle can still fail at a single copy. [CycleResults](../Lean/CycleResults.lean) also collects lifting and repair results. [Obstruction](../Lean/Obstruction.lean) and [LiftResults](../Lean/LiftResults.lean) concern restricted repair methods.
* **Demand with a full central flattening.** In [DemandTheorem](../Lean/DemandTheorem.lean), let $r_i$ be the rank across the cut isolating site $i$. If $r_p=\prod_{i\ne p}r_i$ at some site, the two tests agree for every supply. Look for `Eto.Rebuild.intrinsic` and `Tensor.Arrays.full_demand_iff`. [RebuildResults](../Lean/RebuildResults.lean) indexes the construction.

## 3. Equivalent formulations of the missing implication

These are different ways to state what still has to be proved. Passing from one formulation to another does not remove its remaining quantifier.

| Formulation | What would close the gap | Source |
|---|---|---|
| [Permutation tests](Permutations.md) | Upgrade bounded tests to the full criterion for the same fixed tensors. | [BandTheorem](../Lean/BandTheorem.lean) |
| [Signed tests](Signs.md) | Exclude signed witnesses of every degree from their exclusion up to every fixed exponential scale. The threshold in the bounded version can depend on that scale. | [SignedCriterion](../Lean/SignedCriterion.lean) |
| [Two rounded arrays](Rounded.md) | Derive exact restrictions from the two-point reconstruction. A separation would force long lists with the obstruction described in the guide. | [NearOrder](../Lean/NearOrder.lean) · [NearCarry](../Lean/NearCarry.lean) |
| [Lists of integral lifts](Pools.md) | Obtain the size control required for bounded pools. | [PoolOrder](../Lean/PoolOrder.lean) |
| [Prime fields](Fibres.md) | Rule out or realize the two simultaneous conditions of `separation_iff` for one fixed pair. | [FibreGap](../Lean/FibreGap.lean) |
| [Independent rows](Rows.md) | Achieve a normalized cost strictly below one in the adjusted tests at each requested rate. | [RowBoundary](../Lean/RowBoundary.lean) · [RowThreshold](../Lean/RowThreshold.lean) |

## 4. How to read the obstruction

Changing one matrix in a given product does not exhaust the supply's possible transformations. In the [worked example](Example.md), a linear functional kills all sums obtained by changing one site at a time. The target has nonzero value under that functional. Two coordinated changes can nevertheless recover the target. Thus the failure of one strategy cannot certify a separating pair.

## Source layout

[PartialResults](../Lean/PartialResults.lean) imports the 17 entry modules and prints the axiom dependencies of all 1,178 distinct named targets, including earlier dependencies. This count is an audit inventory. It includes definitions and supporting lemmas as well as theorems. The [module index](Modules.tsv) maps each source to its group and digest.
