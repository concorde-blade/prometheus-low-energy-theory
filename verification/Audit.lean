module
import all SpectralWindow
import all Transport
import all Limits
import all Filters
import all Energy
import all Words
import all Reset
import all LocalKernel
import all Neumann
import all RootBudget
import all BallLayers
import all LocalColumns
import all EnergyBasis
import all Refilter
import all UniformScales
import all DoubleFilter
import all Schedule
import all MovingTail
import all TailSum
import all CommonRotation
import all LayerState
import all StepRule
import all JointBalls
import all WeightedSchur
import all WindowChain
import all FiberClusters
import all FiberProjection
import all FiberOperators
import all ContactStep
import all TruncateStep
import all RotationCalculus
import all BlockBounds
import all LocalFlow
import all PathDecay
import all BallNet
import all TwoContacts
import all TruncatedSource
import all AnnularMove
import all ScalePrice
import all CommonLayers
import all TailStep
import all MassColumn
import all MassSchur
import all LiftCost
import all TransportRule
import all HilbertTransport
import all JointResolution
import all UniformTransport
import all FrameBound
import all FromBallData
import all RecordedFlow
import all StopProduct
import all StopTail
import all StopWindow
import all InteractionPath
import all UniformPath
import all Rayleigh
import all DetectorQuotient
import all SquareCharges
import all DetectorSquare
import all DetectorBands
import all BandOverlap
import all RoughEnergy
import all GradedLocality
import all ContactSchur
import all LocalDetector
import all CoordinateFilter
import all DriveContact
import all WideDifference
import all BareFrequency
import all FilteredSource
import all LinearBudget
import all DetectorFromBalls
import all RoutedPath
import all PhysicalCompare
import all FullPath
import all OrthoCoordinates
import all GroundEnergy
import all WindowProjection
import all PaddedSpectrum
import all FiniteFunctional
import all IntrinsicFilter
import all SiteCompression
import all PhysicalWindow
import all Unperturbed
import all InvariantMultiplier
import all RegionAlgebra
import all RestrictedRows
import all ContactColumn
import all ShellReduction
import all RowsAtSites
import all FromIncrements


#print axioms LowWindow.backwards
#print axioms LowWindow.zero_outside
#print axioms LowWindow.full_support
#print axioms LowWindow.reduced_support
#print axioms LowWindow.exact_vectors
#print axioms Transport.orthogonal
#print axioms Transport.metric_contract
#print axioms Transport.center
#print axioms Transport.step
#print axioms Transport.radius_slack
#print axioms Scales.weighted_series
#print axioms Scales.increments
#print axioms Scales.fixed_volume
#print axioms Scales.right_zero
#print axioms Scales.finite_transport
#print axioms Scales.common_unitary
#print axioms Filters.narrow
#print axioms Filters.refilter
#print axioms Filters.left_mix
#print axioms Filters.two_widths
#print axioms Energy.cancellation
#print axioms Energy.row_identity
#print axioms Energy.cost_lower
#print axioms Energy.absorb
#print axioms Energy.sharp_quotient
#print axioms Reduction.plus_mul
#print axioms Reduction.minus_mul
#print axioms Reduction.delta2_mul
#print axioms Reduction.cutoff_identity
#print axioms Reduction.bound_prod
#print axioms Reduction.bound_add
#print axioms Reduction.bound_sub
#print axioms Reduction.spectral_free
#print axioms Reduction.single_gate
#print axioms Reduction.compose
#print axioms Reduction.word_bound
#print axioms Reduction.sandwich
#print axioms Reduction.all_words
#print axioms Reduction.operational
#print axioms Reset.parity_sign
#print axioms Reset.extend_isometry
#print axioms Reset.orthogonal_strings
#print axioms Reset.split_entropy
#print axioms Reset.copied_eigenvector
#print axioms Reset.combined_boltzmann
#print axioms ROne.Bi.entry
#print axioms ROne.Bi.mono
#print axioms ROne.Bi.zero
#print axioms ROne.Bi.neg
#print axioms ROne.Bi.add
#print axioms ROne.Bi.mul
#print axioms ROne.Bi.apply
#print axioms ROne.Near.zero
#print axioms ROne.Near.up
#print axioms ROne.Near.add
#print axioms ROne.Near.neg
#print axioms ROne.Near.mul
#print axioms ROne.Weight.one_le
#print axioms ROne.Weight.pos
#print axioms ROne.Packed.bi
#print axioms ROne.Packed.zero
#print axioms ROne.Packed.neg
#print axioms ROne.Packed.mul
#print axioms ROne.Packed.sum
#print axioms ROne.Packed.truncate
#print axioms ROne.Exhausts.near
#print axioms ROne.EntryLimit.bi
#print axioms ROne.EntryLimit.right
#print axioms ROne.EntryLimit.left
#print axioms ROne.Packed.term
#print axioms ROne.geom_price
#print axioms ROne.Packed.poly
#print axioms ROne.poly_identity
#print axioms ROne.remainder_bound
#print axioms ROne.pack_limit
#print axioms ROne.inverse_exists
#print axioms ROne.budget_pos
#print axioms ROne.decay
#print axioms ROne.inv_step
#print axioms ROne.tail_price
#print axioms ROne.sum_price
#print axioms ROne.root_summable
#print axioms ROne.growth_rows
#print axioms ROne.ball_sum
#print axioms ROne.ball_bi
#print axioms ROne.pack_layers
#print axioms ROne.BallData.support
#print axioms ROne.BallData.bound
#print axioms ROne.BallData.row_identity
#print axioms ROne.Reference.factor
#print axioms ROne.Reference.small
#print axioms ROne.Reference.normalize
#print axioms ROne.Col.pos
#print axioms ROne.Col.norm
#print axioms ROne.Col.neg
#print axioms ROne.Col.zero
#print axioms ROne.Col.sum
#print axioms ROne.Col.present
#print axioms ROne.Col.tails
#print axioms ROne.Col.of_layers
#print axioms ROne.Col.map
#print axioms ROne.Packed.act
#print axioms ROne.InverseData.correct
#print axioms ROne.BasisData.coeff_band
#print axioms ROne.BasisData.zero_iff
#print axioms ROne.BasisData.coeff_mulVec
#print axioms ROne.BasisData.zero_chain
#print axioms ROne.gather_apply
#print axioms ROne.SiteFrame.recover
#print axioms ROne.SiteFrame.supported
#print axioms ROne.SiteFrame.collect
#print axioms ROne.SiteFrame.defect
#print axioms ROne.Shells.pack
#print axioms ROne.Shells.base
#print axioms ROne.absorb_power
#print axioms ROne.BallPropagation.extend
#print axioms ROne.Uniform.hs
#print axioms ROne.Uniform.htc
#print axioms ROne.Uniform.scale_ge
#print axioms ROne.Uniform.scale_pos
#print axioms ROne.Uniform.threshold_pos
#print axioms ROne.Uniform.need₁
#print axioms ROne.Uniform.need₂
#print axioms ROne.Uniform.narrower
#print axioms ROne.Uniform.small_price
#print axioms ROne.Uniform.ref_nonneg
#print axioms ROne.Uniform.error_nonneg
#print axioms ROne.Uniform.error_price
#print axioms ROne.Uniform.error_column
#print axioms ROne.InverseData.triple
#print axioms ROne.double_filter
#print axioms ROne.row_tails
#print axioms ROne.Schedule.initial_budget
#print axioms ROne.Schedule.exists_schedule
#print axioms ROne.Schedule.radius_pos
#print axioms ROne.Schedule.u_ge
#print axioms ROne.Schedule.one
#print axioms ROne.Schedule.u_pos
#print axioms ROne.Schedule.u_succ
#print axioms ROne.Schedule.r_succ
#print axioms ROne.Schedule.pay_s
#print axioms ROne.Schedule.pay
#print axioms ROne.Schedule.pay_one
#print axioms ROne.Schedule.combine
#print axioms ROne.Schedule.Valid.ready
#print axioms ROne.Schedule.Valid.next
#print axioms ROne.Schedule.all_scales
#print axioms ROne.Schedule.weight_summable
#print axioms ROne.Schedule.weighted
#print axioms ROne.Schedule.total_nonneg
#print axioms ROne.Schedule.costs
#print axioms ROne.Schedule.exp_linear
#print axioms ROne.product_kernel
#print axioms ROne.test_mulVec
#print axioms ROne.Steps.advance
#print axioms ROne.Steps.annihilate
#print axioms ROne.Steps.unitary
#print axioms ROne.Steps.compare_fin
#print axioms ROne.Steps.common
#print axioms ROne.LayerState.tail_pos
#print axioms ROne.LayerState.tail_le
#print axioms ROne.LayerState.residual
#print axioms ROne.LayerState.seed
#print axioms ROne.Rule.iterate
#print axioms ROne.Joint.nonneg
#print axioms ROne.Joint.contract
#print axioms ROne.Joint.resolution
#print axioms ROne.Joint.nested
#print axioms ROne.Joint.idempotent
#print axioms ROne.Joint.unitBound
#print axioms ROne.Restricted.prev
#print axioms ROne.Restricted.qLocal
#print axioms ROne.Restricted.telescope
#print axioms ROne.scalar_schur
#print axioms ROne.InverseData.weighted_schur
#print axioms ROne.wide_linear
#print axioms ROne.Uniform.cutoff_pos
#print axioms ROne.Uniform.small_delta
#print axioms ROne.conditional_window
#print axioms RTwo.Chain.source
#print axioms RTwo.Chain.target
#print axioms RTwo.Chain.append
#print axioms RTwo.Chain.rev
#print axioms RTwo.Short.radius
#print axioms RTwo.Short.recenter
#print axioms RTwo.Short.identical
#print axioms RTwo.Short.localize
#print axioms RTwo.together_self
#print axioms RTwo.Together.symm
#print axioms RTwo.Together.trans
#print axioms RTwo.Together.dist
#print axioms RTwo.Together.visible
#print axioms RTwo.isolated
#print axioms RTwo.Together.same
#print axioms RTwo.cell_local
#print axioms RTwo.weight_eq
#print axioms RTwo.weight_zero
#print axioms RTwo.weight_range
#print axioms RTwo.weight_local
#print axioms RTwo.weight_isolated
#print axioms RTwo.mass_pos
#print axioms RTwo.weight_nonneg
#print axioms RTwo.row_sum
#print axioms RTwo.weight_unit
#print axioms RTwo.detailed
#print axioms RTwo.same_row
#print axioms RTwo.fixes
#print axioms RTwo.idempotent
#print axioms RTwo.pointwise
#print axioms RTwo.metric_nonneg
#print axioms RTwo.fiber_contract
#print axioms RTwo.full_contract
#print axioms RTwo.Diag.kill
#print axioms RTwo.Diag.good_fixes
#print axioms RTwo.Diag.good_bound
#print axioms RTwo.W_bound
#print axioms RTwo.W_band
#print axioms RTwo.W_sq
#print axioms RTwo.W_fixes
#print axioms RTwo.raise_norm
#print axioms RTwo.raise_right
#print axioms RTwo.diagonal_identity
#print axioms RTwo.raise_left
#print axioms RTwo.diag_comm
#print axioms RTwo.outside_comm
#print axioms RTwo.contact_iff
#print axioms RTwo.skew
#print axioms RTwo.first_contact
#print axioms RTwo.perturb_act
#print axioms RTwo.W_action
#print axioms RTwo.first_order
#print axioms RTwo.sum_cost
#print axioms RTwo.all_cost
#print axioms RTwo.defect_cost
#print axioms RTwo.trunc_cost
#print axioms RTwo.cutting_cost
#print axioms RTwo.trunc_left
#print axioms RTwo.trunc_inside
#print axioms RTwo.trunc_comm
#print axioms RTwo.gen_norm
#print axioms RTwo.updated_left
#print axioms RTwo.exact_step
#print axioms RTwo.segment
#print axioms RTwo.evolve_deriv
#print axioms RTwo.unit_time
#print axioms RTwo.flow_norm
#print axioms RTwo.exp_jump
#print axioms RTwo.evolve_norm
#print axioms RTwo.vary
#print axioms RTwo.second_cost
#print axioms RTwo.actual_move
#print axioms RTwo.volume_pos
#print axioms RTwo.sum_ball
#print axioms RTwo.band_bound
#print axioms RTwo.band_B
#print axioms RTwo.band_step
#print axioms RTwo.norm_piece
#print axioms RTwo.bound_B
#print axioms RTwo.bound_L
#print axioms RTwo.bracket_cost
#print axioms RTwo.bracket_sum
#print axioms RTwo.bracket_swap
#print axioms RTwo.moving_deriv
#print axioms RTwo.outgoing_deriv
#print axioms RTwo.undo
#print axioms RTwo.compare_path
#print axioms RTwo.change_flow
#print axioms RTwo.change_bracket
#print axioms RTwo.norm_partial
#print axioms RTwo.skew_sum
#print axioms RTwo.path_bound
#print axioms RTwo.annular_error
#print axioms RTwo.Net.exp_mem
#print axioms RTwo.q_mem
#print axioms RTwo.selector_mem
#print axioms RTwo.diag_mem
#print axioms RTwo.W_mem
#print axioms RTwo.number_congr
#print axioms RTwo.part_mem
#print axioms RTwo.good_mem
#print axioms RTwo.raise_mem
#print axioms RTwo.gen_mem
#print axioms RTwo.cap_ge
#print axioms RTwo.shell_cap
#print axioms RTwo.ball_cap
#print axioms RTwo.contact_bound
#print axioms RTwo.double_contact
#print axioms RTwo.small_L
#print axioms RTwo.updated_cost
#print axioms RTwo.inlet_mono
#print axioms RTwo.ticket_mem
#print axioms RTwo.pay_once
#print axioms RTwo.cut_variation
#print axioms RTwo.cut_cost
#print axioms RTwo.cut_mem
#print axioms RTwo.variation_mul
#print axioms RTwo.mixer_cost
#print axioms RTwo.mixer_near
#print axioms RTwo.source_mem
#print axioms RTwo.turns_skew
#print axioms RTwo.local_skew
#print axioms RTwo.saturate
#print axioms RTwo.approx_left
#print axioms RTwo.site_sep
#print axioms RTwo.approx_full
#print axioms RTwo.turns_mem
#print axioms RTwo.approx_mem
#print axioms RTwo.approx_step
#print axioms RTwo.decay_pos
#print axioms RTwo.sum_nodes
#print axioms RTwo.spend_depth
#print axioms RTwo.shell_price
#print axioms RTwo.increments
#print axioms RTwo.collect_layers
#print axioms RTwo.assemble
#print axioms RTwo.outlet_mono
#print axioms RTwo.far_inlet
#print axioms RTwo.fee_nonneg
#print axioms RTwo.fee_at
#print axioms RTwo.pay_depth
#print axioms RTwo.pay_near
#print axioms RTwo.pay_far
#print axioms RTwo.common_tails
#print axioms RTwo.common_move
#print axioms RTwo.weighted_pos
#print axioms RTwo.weighted_cont
#print axioms RTwo.mass_square
#print axioms RTwo.weighted_inner
#print axioms RTwo.weighted_Q
#print axioms RTwo.balance_matrix
#print axioms RTwo.weighted_symm
#print axioms RTwo.weighted_W
#print axioms RTwo.ratio_pos
#print axioms RTwo.metric_range
#print axioms RTwo.diag_scaled
#print axioms RTwo.root_upper
#print axioms RTwo.root_lower
#print axioms RTwo.ratio_cost
#print axioms RTwo.weighted_B
#print axioms RTwo.add_column
#print axioms RTwo.weighted_mix
#print axioms RTwo.comm_exp
#print axioms RTwo.root_comm
#print axioms RTwo.charge_site
#print axioms RTwo.lift_action
#print axioms RTwo.lift_square
#print axioms RTwo.step_pos
#print axioms RTwo.scale_integer
#print axioms RTwo.fourth_linear
#print axioms RTwo.pay_lift
#print axioms RTwo.transport_step
#print axioms RTwo.transport_rule
#print axioms RTwo.evaluated_transport
#print axioms RTwo.atVector_act
#print axioms RTwo.atVector_dual
#print axioms RTwo.probe_all
#print axioms RTwo.metric_value
#print axioms RTwo.free_value
#print axioms RTwo.hilbert_transport
#print axioms RTwo.Resolution.constants
#print axioms RTwo.Resolution.unital
#print axioms RTwo.Resolution.self
#print axioms RTwo.Resolution.multiply
#print axioms RTwo.Resolution.single_site
#print axioms RTwo.complementary_norm
#print axioms RTwo.Resolution.contract
#print axioms RTwo.physical_mass
#print axioms RTwo.uniform_S7
#print axioms RTwo.gather_site
#print axioms RTwo.gather_contract
#print axioms RTwo.gather_weighted
#print axioms RTwo.spectral_row
#print axioms RTwo.spectral_eigen
#print axioms RTwo.root_eigen
#print axioms RTwo.transport_from_balls
#print axioms RTwo.record_path
#print axioms RTwo.recorded_flow
#print axioms RTwo.chain_identity
#print axioms RTwo.chain_band
#print axioms RTwo.chain_cost
#print axioms RTwo.entry_from_column
#print axioms RTwo.half_sum
#print axioms RTwo.squeeze_product
#print axioms RTwo.rotation_norm
#print axioms RTwo.scale_charge
#print axioms RTwo.rotated_step
#print axioms RTwo.stop_tail
#print axioms RTwo.constraint_charge
#print axioms RTwo.stop_identity
#print axioms RTwo.unit_charge
#print axioms RTwo.stop_error
#print axioms RTwo.stopping
#print axioms RTwo.stretch_ratio
#print axioms RTwo.stretch_radius
#print axioms RTwo.interaction_pos
#print axioms RTwo.interaction_bound
#print axioms RTwo.path_integrated
#print axioms RTwo.FlowWitness.invariant
#print axioms RTwo.uniform_path
#print axioms RTwo.form_cont
#print axioms RTwo.form_scale
#print axioms RTwo.shifted_action
#print axioms RTwo.shifted_form
#print axioms RTwo.shifted_sym
#print axioms RTwo.vanish_form
#print axioms RTwo.saturate_quotient
#print axioms RTwo.max_form
#print axioms RTwo.shifted_witness
#print axioms RTwo.mismatch_row
#print axioms RTwo.inner_column
#print axioms RTwo.dual_vec
#print axioms RTwo.sum_vec
#print axioms RTwo.detector_vec
#print axioms RTwo.detector_pair
#print axioms RTwo.detector_sym
#print axioms RTwo.detector_form
#print axioms RTwo.cost_identity
#print axioms RTwo.detector_sharp
#print axioms RTwo.half_sq
#print axioms RTwo.signed_half
#print axioms RTwo.bi_charge
#print axioms RTwo.load_sq
#print axioms RTwo.square_expand
#print axioms RTwo.swapped_term
#print axioms RTwo.main_cross
#print axioms RTwo.split_square
#print axioms RTwo.rough_square
#print axioms RTwo.vector_frame
#print axioms RTwo.bare_square
#print axioms RTwo.sharp_square
#print axioms RTwo.resolve_vec
#print axioms RTwo.proj_inner
#print axioms RTwo.proj_diagonal
#print axioms RTwo.proj_squares
#print axioms RTwo.spectral_form
#print axioms RTwo.spectral_sym
#print axioms RTwo.entry_vanish
#print axioms RTwo.down_step
#print axioms RTwo.below_zero
#print axioms RTwo.charge_by_square
#print axioms RTwo.rough_cutoff
#print axioms RTwo.slice_sum
#print axioms RTwo.slice_proj
#print axioms RTwo.slice_below
#print axioms RTwo.slice_cost
#print axioms RTwo.slice_fiber
#print axioms RTwo.support_sum_sq
#print axioms RTwo.band_overlap
#print axioms RTwo.bin_down
#print axioms RTwo.slice_estimate
#print axioms RTwo.rough_labels
#print axioms RTwo.rough_energy
#print axioms RTwo.RowTail.add
#print axioms RTwo.RowTail.up
#print axioms RTwo.sector_tail
#print axioms RTwo.spin_tail
#print axioms RTwo.spin_apart
#print axioms RTwo.signed_cost
#print axioms RTwo.point_decay
#print axioms RTwo.signed_decay
#print axioms RTwo.sum_decay
#print axioms RTwo.gradeFee_pos
#print axioms RTwo.signed_schur
#print axioms RTwo.signed_change
#print axioms RTwo.changed_schur
#print axioms RTwo.bare_tail
#print axioms RTwo.signed_eq_graded
#print axioms RTwo.spectral_col
#print axioms RTwo.mismatch_band
#print axioms RTwo.local_rough
#print axioms RTwo.loss_bound
#print axioms RTwo.local_detector
#print axioms RTwo.filter_block
#print axioms RTwo.filter_decreases
#print axioms RTwo.block_ext
#print axioms RTwo.mismatch_block
#print axioms RTwo.filter_mismatch
#print axioms RTwo.cut_spectral
#print axioms RTwo.mixed_spin
#print axioms RTwo.driveFee_nonneg
#print axioms RTwo.drive_price
#print axioms RTwo.drive_ball
#print axioms RTwo.drive_layer
#print axioms RTwo.drive_columns
#print axioms RTwo.ref_diff
#print axioms RTwo.mid_low
#print axioms RTwo.mid_high
#print axioms RTwo.prop_pos
#print axioms RTwo.initial_pos
#print axioms RTwo.y_pos
#print axioms RTwo.diff_nonneg
#print axioms RTwo.power_linear
#print axioms RTwo.wide_difference
#print axioms RTwo.label_cost
#print axioms RTwo.error_identity
#print axioms RTwo.site_bound
#print axioms RTwo.bare_frequency
#print axioms RTwo.origin_column
#print axioms RTwo.err_nonneg
#print axioms RTwo.source_cost
#print axioms RTwo.filtered_source
#print axioms RTwo.lossFee_nonneg
#print axioms RTwo.band_linear
#print axioms RTwo.range_pos
#print axioms RTwo.small_band
#print axioms RTwo.combine_pos
#print axioms RTwo.combine_linear
#print axioms RTwo.decrease_factor
#print axioms RTwo.three_prices
#print axioms RTwo.flowPrice_nonneg
#print axioms RTwo.flow_linear
#print axioms RTwo.detector_from_balls
#print axioms RTwo.path_from_balls
#print axioms RTwo.dress_form
#print axioms RTwo.free_nonneg
#print axioms RTwo.low_conjugate
#print axioms RTwo.radius_positive
#print axioms RTwo.both_positive
#print axioms RTwo.comparison_nonneg
#print axioms RTwo.combine_compare
#print axioms RTwo.comparison_from_balls
#print axioms RTwo.coord_scalar
#print axioms RTwo.coord_line
#print axioms RTwo.coord_aligned
#print axioms RTwo.coord_spectral
#print axioms RTwo.line_resolution
#print axioms RTwo.line_ne_zero
#print axioms RTwo.Ground.le
#print axioms RTwo.Ground.unique
#print axioms RTwo.at_bottom
#print axioms RTwo.spectral_shift
#print axioms RTwo.unitary_norm
#print axioms RTwo.Ground.rotate
#print axioms RTwo.rotate_shift
#print axioms RTwo.finite_resolution
#print axioms RTwo.centered_coordinates
#print axioms RTwo.outside_cut
#print axioms RTwo.window_data
#print axioms RTwo.no_pollution
#print axioms RTwo.pull_self
#print axioms RTwo.pull_mul
#print axioms RTwo.pull_incl
#print axioms RTwo.pull_resolution
#print axioms RTwo.pull_spectral
#print axioms RTwo.padded_apply
#print axioms RTwo.padded_eigen
#print axioms RTwo.padded_self
#print axioms RTwo.padded_exact
#print axioms RTwo.same_label
#print axioms RTwo.window_function
#print axioms RTwo.compression_function
#print axioms RTwo.real_of_resolution
#print axioms RTwo.calc_cut
#print axioms RTwo.calc_self
#print axioms RTwo.calc_mul
#print axioms RTwo.calc_eigen
#print axioms RTwo.calc_pull
#print axioms RTwo.compression_exact
#print axioms RTwo.mode_spec
#print axioms RTwo.shift_bracket
#print axioms RTwo.transfer_action
#print axioms RTwo.transition
#print axioms RTwo.transition_sum
#print axioms RTwo.rotated_self
#print axioms RTwo.rotate_back
#print axioms RTwo.ground_invariant
#print axioms RTwo.retain_spectral
#print axioms RTwo.good_bit
#print axioms RTwo.retain_proj
#print axioms RTwo.good_iff
#print axioms RTwo.shifted_self
#print axioms RTwo.shift_twice
#print axioms RTwo.compression_rotated
#print axioms RTwo.spectral_return
#print axioms RTwo.physical_from_balls
#print axioms RTwo.total_spectral
#print axioms RTwo.zero_good
#print axioms RTwo.free_ground
#print axioms RTwo.free_cut
#print axioms RTwo.zero_coupling
#print axioms RTwo.stable_multiplier
#print axioms RTwo.invariant_sum
#print axioms RTwo.invariant_filter
#print axioms RTwo.preserve_region
#print axioms RTwo.inRegion_adj
#print axioms RTwo.inRegion_good
#print axioms RTwo.local_part
#print axioms RTwo.bare_kills
#print axioms RTwo.referenceH_adj
#print axioms RTwo.referenceH_preserves
#print axioms RTwo.referenceH_local
#print axioms RTwo.referenceH_global
#print axioms RTwo.filter_congr
#print axioms RTwo.filter_inside
#print axioms RTwo.reaches_all
#print axioms RTwo.univ_adj
#print axioms RTwo.refPath_local
#print axioms RTwo.build_restricted
#print axioms RTwo.extent_bound
#print axioms RTwo.anchorFee_pos
#print axioms RTwo.anchor_decay
#print axioms RTwo.anchor_size
#print axioms RTwo.anchor_local
#print axioms RTwo.anchor_sum
#print axioms RTwo.contact_column
#print axioms RTwo.shells_by_path
#print axioms RTwo.filter_shift
#print axioms RTwo.filter_shift_eq
#print axioms RTwo.ballPath_local
#print axioms RTwo.ballPath_end
#print axioms RTwo.ball_propagation
#print axioms RTwo.pair_shells
#print axioms RTwo.rows_exhaust
#print axioms RTwo.row_growth
#print axioms RTwo.frame_contract
#print axioms RTwo.row_frame
#print axioms RTwo.from_increments
#check ROne.Restricted.reference
#check ROne.Reference.normalize
#check ROne.inverse_exists
#check ROne.double_filter
#check ROne.LayerState.seed
#check ROne.Schedule.exists_schedule
#check ROne.Schedule.all_scales
#check ROne.Schedule.weighted
#check ROne.Rule.iterate
#check ROne.Steps.common
#check ROne.wide_linear
#check ROne.conditional_window
#check RTwo.weight_local
#check RTwo.weight_isolated
#check RTwo.full_contract
#check RTwo.raise_left
#check RTwo.first_order
#check RTwo.exact_step
#check RTwo.actual_move
#check RTwo.second_cost
#check RTwo.bound_B
#check RTwo.path_bound
#check RTwo.annular_error
#check RTwo.gen_mem
#check RTwo.double_contact
#check RTwo.updated_cost
#check RTwo.cut_variation
#check RTwo.mixer_near
#check RTwo.approx_full
#check RTwo.approx_step
#check RTwo.increments
#check RTwo.assemble
#check RTwo.common_tails
#check RTwo.common_move
#check RTwo.weighted_W
#check RTwo.weighted_mix
#check RTwo.lift_square
#check RTwo.transport_step
#check RTwo.transport_rule
#check RTwo.evaluated_transport
#check RTwo.probe_all
#check RTwo.hilbert_transport
#check RTwo.Resolution.contract
#check RTwo.uniform_S7
#check RTwo.gather_contract
#check RTwo.gather_weighted
#check RTwo.root_eigen
#check RTwo.transport_from_balls
#check RTwo.recorded_flow
#check RTwo.chain_band
#check RTwo.chain_cost
#check RTwo.entry_from_column
#check RTwo.stop_tail
#check RTwo.constraint_charge
#check RTwo.stop_error
#check RTwo.stopping
#check RTwo.path_integrated
#check RTwo.FlowWitness.invariant
#check RTwo.uniform_path
#check RTwo.shifted_witness
#check RTwo.detector_sharp
#check RTwo.rough_square
#check RTwo.sharp_square
#check RTwo.rough_cutoff
#check RTwo.band_overlap
#check RTwo.rough_energy
#check RTwo.sector_tail
#check RTwo.signed_schur
#check RTwo.changed_schur
#check RTwo.local_rough
#check RTwo.local_detector
#check RTwo.filter_decreases
#check RTwo.filter_mismatch
#check RTwo.cut_spectral
#check RTwo.drive_layer
#check RTwo.drive_columns
#check RTwo.wide_difference
#check RTwo.bare_frequency
#check RTwo.filtered_source
#check RTwo.small_band
#check RTwo.detector_from_balls
#check RTwo.path_from_balls
#check RTwo.both_positive
#check RTwo.comparison_from_balls
#check RTwo.coord_aligned
#check RTwo.line_resolution
#check RTwo.at_bottom
#check RTwo.finite_resolution
#check RTwo.centered_coordinates
#check RTwo.window_data
#check RTwo.no_pollution
#check RTwo.padded_exact
#check RTwo.compression_function
#check RTwo.real_of_resolution
#check RTwo.calc_pull
#check RTwo.compression_exact
#check RTwo.mode_spec
#check RTwo.transfer_action
#check RTwo.transition_sum
#check RTwo.retain_proj
#check RTwo.compression_rotated
#check RTwo.spectral_return
#check RTwo.physical_from_balls
#check RTwo.free_cut
#check RTwo.zero_coupling
#check RTwo.stable_multiplier
#check RTwo.invariant_filter
#check RTwo.preserve_region
#check RTwo.referenceH_preserves
#check RTwo.local_part
#check RTwo.filter_inside
#check RTwo.build_restricted
#check RTwo.contact_column
#check RTwo.filter_shift
#check RTwo.ball_propagation
#check RTwo.pair_shells
#check RTwo.row_frame
#check RTwo.from_increments
#print ROne.Restricted
#print ROne.Shells
#print ROne.BallPropagation
#print ROne.Rule
#print ROne.Estimate
#print ROne.Move
#print RTwo.Net
#print RTwo.OnSite
#print RTwo.Separated
#print RTwo.tailFee
#print RTwo.weighted
#print RTwo.Resolution
#print RTwo.stepFee
#print RTwo.Implements
#print RTwo.Stops
#print RTwo.FlowWitness
#print RTwo.interaction
#print RTwo.stretch
#print RTwo.RowTail
#print RTwo.Decreases
#print RTwo.Apart
#print RTwo.detectorLoss
#print RTwo.mismatch
#print RTwo.Aligned
#print RTwo.Mixed
#print RTwo.driveWeight
#print RTwo.inputFee
#print RTwo.comparisonFee
#print RTwo.physicalRadius
#print RTwo.Ground
#print RTwo.padded
#print RTwo.calcReal
#print RTwo.energyFilter
#print RTwo.retain
#print RTwo.Contact
#print RTwo.extent
#print RTwo.referenceH
#print RTwo.refPath
#print RTwo.ballPath
#print RTwo.Increment
#print RTwo.rowsAt
