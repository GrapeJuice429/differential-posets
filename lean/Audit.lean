import RankDifferences
import CriticalGroups
import TorsionRealization

/-! # Selected statements and their axiom dependencies

Use ReplayProofs.lean to check every project declaration. -/

/-! ## Rank differences -/

#check Differential.factorization
#check Differential.rank_floor_bound
#check Differential.rank_bound
#check Differential.rank_power_bound
#check Differential.positive_rank_diffs
#check Differential.rank_gaps_grow
#check Differential.strict_gap_growth
#check Differential.strict_gap_two
#check Differential.rank_lags
#check Differential.rank_gap_lags
#check Differential.rank_lag_three_estimate
#check Differential.negative_second_differences
#check Differential.negative_third_differences
#check Differential.oscillation_1
#check Differential.oscillation_2
#check Differential.Ordinary.gap_floor
#check Differential.Ordinary.rank_gap_limit
#check Differential.Ordinary.difference_bound
#check Differential.Ordinary.positive_rth
#check Differential.Ordinary.difference_power
#check Differential.counterexample_one
#check Differential.infinitely_many_drops
#check Differential.counterexample_two
#check Differential.all_higher_orders_one
#check Differential.all_higher_orders_two

#print axioms Differential.factorization
#print axioms Differential.rank_floor_bound
#print axioms Differential.rank_bound
#print axioms Differential.rank_power_bound
#print axioms Differential.positive_rank_diffs
#print axioms Differential.rank_gaps_grow
#print axioms Differential.strict_gap_growth
#print axioms Differential.strict_gap_two
#print axioms Differential.rank_lags
#print axioms Differential.rank_gap_lags
#print axioms Differential.rank_lag_three_estimate
#print axioms Differential.negative_second_differences
#print axioms Differential.negative_third_differences
#print axioms Differential.oscillation_1
#print axioms Differential.oscillation_2
#print axioms Differential.Ordinary.gap_floor
#print axioms Differential.Ordinary.rank_gap_limit
#print axioms Differential.Ordinary.difference_bound
#print axioms Differential.Ordinary.positive_rth
#print axioms Differential.Ordinary.difference_power
#print axioms Differential.counterexample_one
#print axioms Differential.infinitely_many_drops
#print axioms Differential.counterexample_two
#print axioms Differential.all_higher_orders_one
#print axioms Differential.all_higher_orders_two

/-! ## Critical groups of balanced words -/

#check Critical.Standard.faithful
#check Critical.Standard.dimension_eq
#check Critical.Standard.critical_group
#check Critical.Paper.eq1
#check Critical.Standard.full_cokernel
#check Critical.Standard.critical_is_torsion
#check Critical.Standard.order_formula
#check Critical.Standard.depends_only
#check Critical.DualTower.restricted_larger
#check Critical.Local.lift_at_prime
#check Critical.Local.lifted_chain
#check Critical.System.cyclic_prime
#check Critical.System.gap_distance
#check Critical.OnePrime.at_three
#check Critical.Young.ranks_generating_function
#check Critical.Gaetz.standard_wreath_branching
#check Critical.Young.bump_greatest
#check Critical.Young.bump_lex
#check Critical.Young.highest_color
#check Critical.Walk.eval_first_difference
#check Critical.DualTower.normal_action
#check Critical.DualTower.below_bottom
#check Critical.Virtual.trivial_summand
#check Critical.Standard.invariant_factors
#check Critical.Standard.single_sizes
#check Critical.quadratic_critical
#check Critical.Standard.modular_dimension
#check Critical.Paper.exact_nullity
#check Critical.Paper.zero_reduction
#check Critical.Standard.unit_count
#check Critical.Standard.relevant_primes
#check Critical.DualTower.single_units
#check Critical.DualTower.interior_units
#check Critical.DualTower.boundary
#check Critical.Paper.boundary_direct
#check Critical.falling_basis
#check Critical.System.mixed_first
#check Critical.System.interior_exact
#check Critical.Examples.one_group
#check Critical.Examples.two_matrix
#check Critical.Examples.two_smith
#check Critical.Examples.two_rising
#check Critical.Standard.induced_permutation
#check Critical.Paper.eq4
#check Critical.System.lower_bottom
#check Critical.System.lower_rank_one
#check Critical.rising_pair_coprime
#check Critical.Standard.reported_group
#check Critical.Standard.reported_discrepancy
#check Critical.Review.S4_three_orders
#check Critical.Examples.three_group
#check Critical.Examples.six_group
#check Critical.Examples.seven_group
#check Critical.Examples.lower_orders
#check Critical.Review.chosen_smith
#check Critical.Orbit.different_branching
#check Critical.Orbit.square_examples
#check Critical.Young.weighted_smith
#check Critical.Paper.weighted
#check Critical.Young.rank_one_rational_smith
#check Critical.Young.rank_one_integral_unique
#check Critical.Young.single_rank_two_rational_smith
#check Critical.Young.single_rank_two_integral_unique
#check Critical.Pencil.smith_in_basis
#check Critical.Young.polynomial_smith_iff
#check Critical.Standard.polynomial_smith
#check Critical.DualTower.classification
#check Critical.Paper.tower
#check Critical.Gaetz.symmetric_subgroup
#check Critical.Gaetz.dual_normSq
#check Critical.Gaetz.dual_no_fusion
#check Critical.Gaetz.dual_first_class_size
#check Critical.Gaetz.eventually_components
#check Critical.Gaetz.tower_regular_block
#check Critical.Gaetz.eventually_fixed_wreath
#check Critical.Descent.deficit_sum
#check Critical.Descent.descend_pivot
#check Critical.DualTower.multiplicity_free_iff

#print axioms Critical.Standard.faithful
#print axioms Critical.Standard.dimension_eq
#print axioms Critical.Standard.critical_group
#print axioms Critical.Paper.eq1
#print axioms Critical.Standard.full_cokernel
#print axioms Critical.Standard.critical_is_torsion
#print axioms Critical.Standard.order_formula
#print axioms Critical.Standard.depends_only
#print axioms Critical.DualTower.restricted_larger
#print axioms Critical.Local.lift_at_prime
#print axioms Critical.Local.lifted_chain
#print axioms Critical.System.cyclic_prime
#print axioms Critical.System.gap_distance
#print axioms Critical.OnePrime.at_three
#print axioms Critical.Young.ranks_generating_function
#print axioms Critical.Gaetz.standard_wreath_branching
#print axioms Critical.Young.bump_greatest
#print axioms Critical.Young.bump_lex
#print axioms Critical.Young.highest_color
#print axioms Critical.Walk.eval_first_difference
#print axioms Critical.DualTower.normal_action
#print axioms Critical.DualTower.below_bottom
#print axioms Critical.Virtual.trivial_summand
#print axioms Critical.Standard.invariant_factors
#print axioms Critical.Standard.single_sizes
#print axioms Critical.quadratic_critical
#print axioms Critical.Standard.modular_dimension
#print axioms Critical.Paper.exact_nullity
#print axioms Critical.Paper.zero_reduction
#print axioms Critical.Standard.unit_count
#print axioms Critical.Standard.relevant_primes
#print axioms Critical.DualTower.single_units
#print axioms Critical.DualTower.interior_units
#print axioms Critical.DualTower.boundary
#print axioms Critical.Paper.boundary_direct
#print axioms Critical.falling_basis
#print axioms Critical.System.mixed_first
#print axioms Critical.System.interior_exact
#print axioms Critical.Examples.one_group
#print axioms Critical.Examples.two_matrix
#print axioms Critical.Examples.two_smith
#print axioms Critical.Examples.two_rising
#print axioms Critical.Standard.induced_permutation
#print axioms Critical.Paper.eq4
#print axioms Critical.System.lower_bottom
#print axioms Critical.System.lower_rank_one
#print axioms Critical.rising_pair_coprime
#print axioms Critical.Standard.reported_group
#print axioms Critical.Standard.reported_discrepancy
#print axioms Critical.Review.S4_three_orders
#print axioms Critical.Examples.three_group
#print axioms Critical.Examples.six_group
#print axioms Critical.Examples.seven_group
#print axioms Critical.Examples.lower_orders
#print axioms Critical.Review.chosen_smith
#print axioms Critical.Orbit.different_branching
#print axioms Critical.Orbit.square_examples
#print axioms Critical.Young.weighted_smith
#print axioms Critical.Paper.weighted
#print axioms Critical.Young.rank_one_rational_smith
#print axioms Critical.Young.rank_one_integral_unique
#print axioms Critical.Young.single_rank_two_rational_smith
#print axioms Critical.Young.single_rank_two_integral_unique
#print axioms Critical.Pencil.smith_in_basis
#print axioms Critical.Young.polynomial_smith_iff
#print axioms Critical.Standard.polynomial_smith
#print axioms Critical.DualTower.classification
#print axioms Critical.Paper.tower
#print axioms Critical.Gaetz.symmetric_subgroup
#print axioms Critical.Gaetz.dual_normSq
#print axioms Critical.Gaetz.dual_no_fusion
#print axioms Critical.Gaetz.dual_first_class_size
#print axioms Critical.Gaetz.eventually_components
#print axioms Critical.Gaetz.tower_regular_block
#print axioms Critical.Gaetz.eventually_fixed_wreath
#print axioms Critical.Descent.deficit_sum
#print axioms Critical.Descent.descend_pivot
#print axioms Critical.DualTower.multiplicity_free_iff

/-! ## A realization theorem for torsion in differential posets -/

#check TorsionRealization.up_torsion_iff
#check TorsionRealization.gram_torsion_iff
#check TorsionRealization.realization_iff
#check TorsionRealization.Paper.literal_iff
#check TorsionRealization.simultaneous_marked
#check TorsionRealization.Direct.simultaneous_direct
#check TorsionRealization.simultaneous_modulus
#check TorsionRealization.Paper.displayed_modulus
#check TorsionRealization.Direct.genuine_switch
#check TorsionRealization.explicit_torsion
#check TorsionRealization.quadratic_torsion
#check TorsionRealization.Direct.both_bounds
#check TorsionRealization.Core.Lines.star
#check TorsionRealization.Core.Lines.gap
#check TorsionRealization.Core.Lines.glue_admissible
#check TorsionRealization.Round.generator_budget
#check TorsionRealization.Round.sparse_switch
#check TorsionRealization.Round.Tour.midpoint
#check TorsionRealization.Round.Tour.hamilton
#check TorsionRealization.Round.Tour.reserved
#check TorsionRealization.Paper.shifted_glue_parameters
#check TorsionRealization.Paper.odd_parameter
#check TorsionRealization.Ambient.row_dual
#check TorsionRealization.gramForm_toG
#check TorsionRealization.toG_mem_mark
#check TorsionRealization.Lifts.exists_numerator
#check TorsionRealization.Lifts.relation
#check TorsionRealization.Lifts.present_kernel
#check TorsionRealization.outer_decomposition_shapes
#check TorsionRealization.isometry_of_numerator
#check TorsionRealization.ordinary_parity
#check TorsionRealization.cyclic_three_covers
#check TorsionRealization.Special.construction
#check TorsionRealization.Design.all_large_copies
#check TorsionRealization.Design.Cover.explicit_copies
#check TorsionRealization.Design.six_all_large
#check TorsionRealization.Design.Cover.paper_x
#check TorsionRealization.Design.Cover.paper_u
#check TorsionRealization.Design.Cover.nonvacuous
#check TorsionRealization.marked_iff_square_order
#check TorsionRealization.elementary_family
#check TorsionRealization.Direct.direct_critical
#check TorsionRealization.Direct.actual_family
#check TorsionRealization.Table64.five_examples
#check TorsionRealization.Compression.Forest.reduced
#check TorsionRealization.least_torsion_parameter
#check TorsionRealization.ordinary_classification_below_twelve
#check TorsionRealization.Eight.Chen.common_template
#check TorsionRealization.Checks.Threshold.same_schedule_actual
#check TorsionRealization.least_odd_torsion_parameter
#check TorsionRealization.binary_split_iff
#check TorsionRealization.binary_cyclic_iff
#check TorsionRealization.binary_torsion_iff
#check TorsionRealization.binary_same_ranks
#check TorsionRealization.Binary.four_one_star
#check TorsionRealization.ordinary_classification_twelve
#check TorsionRealization.TwelveBinary.first_plane
#check TorsionRealization.TwelveBinary.second_plane_exact
#check TorsionRealization.twelve_planes_distinct
#check TorsionRealization.TwelveTernary.realize
#check TorsionRealization.small_groups_iff
#check TorsionRealization.small_marked_iff

#print axioms TorsionRealization.up_torsion_iff
#print axioms TorsionRealization.gram_torsion_iff
#print axioms TorsionRealization.realization_iff
#print axioms TorsionRealization.Paper.literal_iff
#print axioms TorsionRealization.simultaneous_marked
#print axioms TorsionRealization.Direct.simultaneous_direct
#print axioms TorsionRealization.simultaneous_modulus
#print axioms TorsionRealization.Paper.displayed_modulus
#print axioms TorsionRealization.Direct.genuine_switch
#print axioms TorsionRealization.explicit_torsion
#print axioms TorsionRealization.quadratic_torsion
#print axioms TorsionRealization.Direct.both_bounds
#print axioms TorsionRealization.Core.Lines.star
#print axioms TorsionRealization.Core.Lines.gap
#print axioms TorsionRealization.Core.Lines.glue_admissible
#print axioms TorsionRealization.Round.generator_budget
#print axioms TorsionRealization.Round.sparse_switch
#print axioms TorsionRealization.Round.Tour.midpoint
#print axioms TorsionRealization.Round.Tour.hamilton
#print axioms TorsionRealization.Round.Tour.reserved
#print axioms TorsionRealization.Paper.shifted_glue_parameters
#print axioms TorsionRealization.Paper.odd_parameter
#print axioms TorsionRealization.Ambient.row_dual
#print axioms TorsionRealization.gramForm_toG
#print axioms TorsionRealization.toG_mem_mark
#print axioms TorsionRealization.Lifts.exists_numerator
#print axioms TorsionRealization.Lifts.relation
#print axioms TorsionRealization.Lifts.present_kernel
#print axioms TorsionRealization.outer_decomposition_shapes
#print axioms TorsionRealization.isometry_of_numerator
#print axioms TorsionRealization.ordinary_parity
#print axioms TorsionRealization.cyclic_three_covers
#print axioms TorsionRealization.Special.construction
#print axioms TorsionRealization.Design.all_large_copies
#print axioms TorsionRealization.Design.Cover.explicit_copies
#print axioms TorsionRealization.Design.six_all_large
#print axioms TorsionRealization.Design.Cover.paper_x
#print axioms TorsionRealization.Design.Cover.paper_u
#print axioms TorsionRealization.Design.Cover.nonvacuous
#print axioms TorsionRealization.marked_iff_square_order
#print axioms TorsionRealization.elementary_family
#print axioms TorsionRealization.Direct.direct_critical
#print axioms TorsionRealization.Direct.actual_family
#print axioms TorsionRealization.Table64.five_examples
#print axioms TorsionRealization.Compression.Forest.reduced
#print axioms TorsionRealization.least_torsion_parameter
#print axioms TorsionRealization.ordinary_classification_below_twelve
#print axioms TorsionRealization.Eight.Chen.common_template
#print axioms TorsionRealization.Checks.Threshold.same_schedule_actual
#print axioms TorsionRealization.least_odd_torsion_parameter
#print axioms TorsionRealization.binary_split_iff
#print axioms TorsionRealization.binary_cyclic_iff
#print axioms TorsionRealization.binary_torsion_iff
#print axioms TorsionRealization.binary_same_ranks
#print axioms TorsionRealization.Binary.four_one_star
#print axioms TorsionRealization.ordinary_classification_twelve
#print axioms TorsionRealization.TwelveBinary.first_plane
#print axioms TorsionRealization.TwelveBinary.second_plane_exact
#print axioms TorsionRealization.twelve_planes_distinct
#print axioms TorsionRealization.TwelveTernary.realize
#print axioms TorsionRealization.small_groups_iff
#print axioms TorsionRealization.small_marked_iff
