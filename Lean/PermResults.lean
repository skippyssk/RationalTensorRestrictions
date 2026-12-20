import BandTheorem

/-! # Permutation tests and the coefficient bound

This checks the public theorems in all eighteen modules. It leaves the general
implication from modular comparison to exact restriction open.
-/

#print axioms Eto.PermTest.short_of_band
#print axioms Eto.PermTest.dyadic_iff_boundedBand
#print axioms Eto.PermTest.upgrade_iff_promotion
#print axioms Eto.PermTest.q47_iff_upgrade
#print axioms Eto.PermTest.separating_pair
#print axioms Tensor.Arrays.deletion_iff_permutation_upgrade
#print axioms Eto.PermTest.reject
#print axioms Eto.PermTest.bounded_perm
#print axioms Eto.PermTest.binary_expand
#print axioms Eto.PermTest.perm_masks
#print axioms Eto.PermTest.extract
#print axioms Eto.PermTest.expand
#print axioms Eto.PermTest.symmSum_invariant
#print axioms Eto.PermTest.symmSum_bound
#print axioms Eto.PermTest.packet_span
#print axioms Eto.PermTest.symmSum_pair
#print axioms Eto.PermTest.symmSum_cancel
#print axioms Eto.PermTest.symmSum_nonzero
#print axioms Eto.PermTest.compressed_perms
#print axioms Eto.PermTest.nonzero_row
#print axioms Eto.PermTest.perm_of_separator
#print axioms Eto.PermTest.exact_iff_perm
#print axioms Eto.PermTest.height_diverges
#print axioms Eto.PermTest.image_value
#print axioms Eto.PermTest.polar_sum
#print axioms Eto.PermTest.blind_of_zero
#print axioms Eto.PermTest.push_dot
#print axioms Eto.PermTest.push_bound
#print axioms Eto.PermTest.perm_card
#print axioms Eto.PermTest.selected
#print axioms Eto.PermTest.sparse_comp
#print axioms Eto.PermTest.tiny_masks
#print axioms Eto.PermTest.tiny_detect
#print axioms Eto.PermTest.paste_tiny
#print axioms Eto.PermTest.tiny_orbit
#print axioms Eto.PermTest.pad_value
#print axioms Eto.PermTest.Family.suffix
#print axioms Eto.PermTest.key_eq
#print axioms Eto.PermTest.row_eq
#print axioms Eto.PermTest.grouped_sum
#print axioms Eto.PermTest.transport
#print axioms Eto.PermTest.vanishing
#print axioms Eto.PermTest.window
#print axioms Eto.PermTest.reject_band
#print axioms Eto.PermTest.boundedBand_of_dyadic
#print axioms Eto.PermTest.exact_iff_fullBand
#print axioms Eto.PermTest.window_rate
#print axioms Eto.PermTest.value_move
#print axioms Eto.PermTest.word_family
