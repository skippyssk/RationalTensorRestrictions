import ChainRepair
import CyclePrice
import LocalRank
import Multiplicity
import NearTrace
import Shared
import SharpHeight

/-! # Joint linear tests and cycles, with the precise remaining implication

The reduction to Promotion is an equivalence. This file contains no
assertion of that proposition for arbitrary input arrays.
-/

#print axioms Eto.choose_minor
#print axioms Eto.Chain.gate_binary
#print axioms Eto.Chain.gate_row
#print axioms Eto.Chain.power
#print axioms Eto.Chain.repair_binary
#print axioms Eto.Chain.repair_indicator
#print axioms Eto.Chain.repair_sum
#print axioms Eto.Chain.repair
#print axioms Eto.Chain.failure_and_repair
#print axioms Tensor.Arrays.cycle_price_iff
#print axioms Tensor.Arrays.cycle_weighted_iff
#print axioms Tensor.Arrays.cycle_diag_iff
#print axioms Tensor.Arrays.cycle_diag_weighted_capacity
#print axioms Tensor.Arrays.cycle_diag_capacity
#print axioms Eto.ExactRestriction.trans
#print axioms Eto.ExactRestriction.scale_iff
#print axioms Eto.fullMasks_of_exact
#print axioms Eto.integral_span_iff
#print axioms Eto.FullMasks.exact
#print axioms Eto.RingNet.root_rank
#print axioms Eto.RingNet.merge
#print axioms Eto.MixedCover.select
#print axioms Eto.MixedCover.by_rank
#print axioms Eto.MixedCover.exact_local
#print axioms Eto.Chain.short
#print axioms Eto.Chain.long
#print axioms Eto.shortMasks_of_dyadic
#print axioms Eto.two_mask_orders
#print axioms Eto.two_cleared_orders
#print axioms Eto.agreement_iff_promotion
#print axioms Tensor.Arrays.deletion_iff_promotion
#print axioms Eto.ShortMasks.contract_bound
#print axioms Eto.ShortMasks.dyadic
#print axioms Eto.minor_height
#print axioms Eto.MixedCover.piece
#print axioms Eto.MixedCover.patch
#print axioms Eto.MixedCover.trim_binary
#print axioms Eto.MixedCover.weight_binary
#print axioms Eto.MixedCover.contract_trim
#print axioms Eto.MixedCover.upgrade_selected
#print axioms Eto.MixedCover.upgrade_weighted
#print axioms Eto.MixedCover.upgrade
#print axioms Eto.MixedCover.full_masks
#print axioms Eto.MixedCover.bounded_union
#print axioms Eto.MixedCover.intersection_binary
#print axioms Eto.MixedCover.weight_intersection
#print axioms Eto.MixedCover.intersection_cost
#print axioms Eto.MixedCover.upgrade_bounded
#print axioms Eto.MixedCover.full_masks_bounded
#print axioms Eto.RingNet.slack_approximate
#print axioms Eto.RingNet.near_trace
#print axioms Eto.RingNet.no_single
#print axioms Eto.RingNet.internal_root
#print axioms Eto.RingNet.internal_size
#print axioms Eto.RingNet.split_sum
#print axioms Eto.Pivot.of_scaled
#print axioms Eto.Pivot.of_adjugate
#print axioms Eto.Pivot.Coordinates.add_rows
#print axioms Eto.Pivot.Coordinates.span_tight
#print axioms Eto.Pivot.Coordinates.full_tight
#print axioms Eto.Pivot.Coordinates.span
#print axioms Eto.Pivot.Coordinates.full
#print axioms Eto.RingNet.rigid
#print axioms Eto.RingNet.budget
#print axioms Eto.RingNet.coord_inj
#print axioms Eto.RingNet.color_code
#print axioms Eto.RingNet.codes
#print axioms Eto.RingNet.distill
#print axioms Eto.RingNet.pack_join
#print axioms Eto.RingNet.unpack_join
#print axioms Eto.RingNet.power_iff
#print axioms Eto.RingNet.exact_images
#print axioms Eto.RingNet.tiny
#print axioms Eto.RingNet.capacity
#print axioms Eto.RingNet.iff_capacity
#print axioms Eto.RingNet.iff_exact
#print axioms Eto.RingNet.triangle_strict
#print axioms Eto.RingNet.efficient
#print axioms Eto.RingNet.sum_wire
#print axioms Eto.RingNet.wire_iff
#print axioms Eto.RingNet.wire_power
#print axioms Eto.RingNet.diag_rank_at
#print axioms Eto.RingNet.diag_rank
#print axioms Eto.RingNet.upper
#print axioms Eto.Shared.eval
#print axioms Eto.Shared.carry
#print axioms Eto.Shared.pair
#print axioms Eto.Shared.joint_iff
#print axioms Eto.Shared.Joint.decompositions
#print axioms Eto.Shared.modular_iff
#print axioms Eto.Chain.miss
#print axioms Eto.Chain.linear_failure
#print axioms Eto.Chain.near_quadratic
#print axioms Eto.Chain.replace
#print axioms Eto.RingNet.slack_sum
#print axioms Eto.RingNet.split_slack_exact
#print axioms Eto.RingNet.split_slack
#print axioms Eto.short_detection
#print axioms Eto.short_precision
#print axioms Eto.Pivot.complete
#print axioms Eto.mass_rate
#print axioms Eto.enough
#print axioms Eto.finite_iff
#print axioms Eto.exact_iff_finite
#print axioms Eto.RingNet.open_wire
#print axioms Eto.RingNet.shut_wire
#print axioms Eto.RingNet.trace_iff
#print axioms Eto.RingNet.trace_rate_iff
#print axioms Eto.WireTree.split_cost
