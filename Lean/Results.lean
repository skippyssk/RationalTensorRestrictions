import Consequences
import Sharp
import SquareLoss
import CycleTransfer
import Saturation

/-!
The kernel audit spans the simultaneous laws, their sharpness, the exact
hub and tree cases and the conditional mixed rank bounds. In particular the price
estimate in ADL.crossing and square_loss_nat is a hypothesis.
-/

#print axioms Eto.Joint.Channel.law
#print axioms Eto.Joint.Channel.control
#print axioms Eto.Joint.Witness.bound
#print axioms Eto.Joint.Witness.conditional_average
#print axioms Eto.Joint.Witness.conditional
#print axioms Eto.Joint.Witness.conditional_tuple
#print axioms Eto.Joint.Witness.conditional_observable
#print axioms Eto.Joint.channel_of_words
#print axioms Eto.Joint.universal

#print axioms Eto.Gibbs.entropy_mix
#print axioms Eto.Gibbs.entropy_tuple
#print axioms Eto.Gibbs.entropy_proj
#print axioms Eto.Gibbs.chain_entropy

#print axioms Eto.Overlap.detect_complex
#print axioms Eto.Overlap.masked_columns
#print axioms Eto.Overlap.profile_columns
#print axioms Eto.Overlap.boundary_columns
#print axioms Eto.Overlap.crossing_iff
#print axioms Eto.Overlap.crossing_independent
#print axioms Eto.Overlap.boundary_rows
#print axioms Eto.Overlap.masked_rows
#print axioms Eto.Overlap.tagged_rows

#print axioms Eto.Incidence.block_image
#print axioms Eto.Incidence.block_bound
#print axioms Eto.Incidence.fiber_zero
#print axioms Eto.Incidence.glued
#print axioms Eto.Incidence.shared_word
#print axioms Eto.Incidence.regions
#print axioms Eto.Incidence.attain
#print axioms Eto.Incidence.ones
#print axioms Eto.Incidence.cost_required
#print axioms Eto.Incidence.flatten_rank_le
#print axioms Eto.Incidence.tucker
#print axioms Eto.Incidence.full_columns

#print axioms Eto.Loss.row_entropy
#print axioms Eto.Loss.row_pairing

#print axioms Eto.OneStep.exact_restriction
#print axioms Eto.OneStep.dyadic

#print axioms Eto.Hub.realize
#print axioms Eto.Hub.build
#print axioms Eto.Hub.one
#print axioms Eto.Hub.iff_fits
#print axioms Eto.Hub.iff_one
#print axioms Eto.Hub.exact_of_full
#print axioms Eto.Hub.canonical

#print axioms Tensor.Arrays.hub_iff

#print axioms Eto.Angle.near_images
#print axioms Eto.Angle.word_rect
#print axioms Eto.Angle.transformed_sum
#print axioms Eto.Angle.route_of_dec
#print axioms Eto.Angle.empirical_route
#print axioms Eto.Angle.law
#print axioms Eto.Angle.selected_rect
#print axioms Eto.Angle.selected_cost
#print axioms Eto.Angle.spoke
#print axioms Eto.Angle.PriceEstimate.robust
#print axioms Eto.Angle.entropy_of_robust
#print axioms Eto.Angle.binary_bound
#print axioms Eto.Angle.square_bound
#print axioms Eto.Angle.square_gap_nat
#print axioms Eto.Angle.square_loss_nat

#print axioms Eto.Cycle.tag_entropy
#print axioms Eto.Cycle.empirical_bound
#print axioms Eto.Cycle.simultaneous
#print axioms Eto.Cycle.pooled
#print axioms Eto.Cycle.mixture
#print axioms Eto.Cycle.scaled_mixture
#print axioms Eto.Cycle.transfer
#print axioms Eto.Cycle.weighted_transfer
#print axioms Eto.Cycle.mean_rigid_ring

#print axioms Eto.rational_regions
#print axioms Eto.ADL.all_groups
#print axioms Eto.ADL.crossing
#print axioms Eto.ADL.hub

#print axioms Eto.Incidence.all_project

#print axioms Eto.ExactRestriction.dyadic
#print axioms Eto.Hub.iff_exact
#print axioms Eto.OneStep.rank_map
#print axioms Eto.OneStep.reverse_maps
#print axioms Eto.OneStep.trans
#print axioms Eto.OneStep.reverse

#print axioms Eto.WireTree.path
#print axioms Eto.WireTree.path_below
#print axioms Eto.WireTree.path_kids_succ
#print axioms Eto.WireTree.joinChild_split
#print axioms Eto.WireTree.frame
#print axioms Eto.WireTree.rank_le
#print axioms Eto.WireTree.sum_net
#print axioms Eto.WireTree.contract
#print axioms Eto.WireTree.Frame.slice
#print axioms Eto.WireTree.Frame.child
#print axioms Eto.WireTree.Frame.expand
#print axioms Eto.WireTree.Frame.recurrence
#print axioms Eto.WireTree.build
#print axioms Eto.WireTree.necessary
#print axioms Eto.WireTree.one
#print axioms Eto.WireTree.iff_fits
#print axioms Eto.WireTree.iff_one
#print axioms Eto.WireTree.exact_of_tree
#print axioms Eto.WireTree.iff_exact
#print axioms Eto.WireTree.adl
#print axioms Eto.WireTree.path_test
#print axioms Eto.WireTree.dim_bound
#print axioms Eto.WireTree.factor
#print axioms Eto.WireTree.embed
#print axioms Eto.WireTree.via_envelope
#print axioms Eto.WireTree.Saturated.recover
#print axioms Eto.WireTree.Saturated.realize
#print axioms Eto.WireTree.Saturated.one
#print axioms Eto.WireTree.Saturated.iff_cuts
#print axioms Eto.WireTree.Saturated.iff_one
#print axioms Eto.WireTree.Saturated.iff_exact
#print axioms Eto.WireTree.Saturated.adl

#print axioms Tensor.Arrays.tree_iff
#print axioms Tensor.Arrays.saturated_iff
