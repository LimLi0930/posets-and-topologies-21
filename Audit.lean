import T21

-- Print the types of the main results and inspect the axioms they use.
#check T21.Minima.fixedLabels
#check T21.Anchor.fixed_four
#check T21.Pivot.finite_deletion
#check T21.Arithmetic.totals21_of_equations

#print axioms T21.Minima.fixedLabels
#print axioms T21.Anchor.five_anchor
#print axioms T21.Anchor.fixed_pair
#print axioms T21.Pivot.orderSelection
#print axioms T21.Pivot.child_optional
#print axioms T21.Pivot.deletion
#print axioms T21.Pivot.base_count
#print axioms T21.Pivot.deletion_count
#print axioms T21.Pivot.finite_deletion
#print axioms T21.Arithmetic.smallerCase
#print axioms T21.Arithmetic.stirlingExact
#print axioms T21.Arithmetic.recoveredMoments21
#print axioms T21.Arithmetic.totals21
#print axioms T21.Arithmetic.solution21
#print axioms T21.Arithmetic.totals21_of_equations
#print axioms T21.Anchor.fixed_four

-- Cardinalities defined directly from the mathematical objects.
#check T21.Transform.stirling_transform
#check T21.Transform.graph_transform
#check T21.General.first_deletion
#check T21.Examples.zero
#check T21.Examples.one
#check T21.Examples.two
#check T21.Examples.three
#print T21.Bridge.RequiredInputs
#check T21.Bridge.actual_totals_of_inputs

#print axioms T21.Topology.finiteBijection
#print axioms T21.Topology.t0_iff_antisymmetric
#print axioms T21.General.posetSelection
#print axioms T21.General.posets_count
#print axioms T21.General.first_deletion
#print axioms T21.Partition.preorderBijection
#print axioms T21.Partition.topologyBijection
#print axioms T21.Partition.sum_over_partitions
#print axioms T21.Transform.stirling_transform
#print axioms T21.Transform.graph_transform
#print axioms T21.Transform.stirling_self
#print axioms T21.Layers.sum_layers
#print axioms T21.Layers.no_empty
#print axioms T21.General.posets_two
#print axioms T21.General.posets_three
#print axioms T21.Transform.stirling_three_two
#print axioms T21.Examples.zero
#print axioms T21.Examples.one
#print axioms T21.Examples.two
#print axioms T21.Examples.three
#print axioms T21.Bridge.equations_of_inputs
#print axioms T21.Bridge.actual_totals_of_inputs

-- Executable recurrences, the small instances and the remaining checks.
#check T21.Executable.correct
#check T21.Executable.four
#check T21.Executable.five
#check T21.Executable.six
#check T21.Executable.seven
#check T21.Executable.eight
#check T21.Reduction.correct
#check T21.Reduction.twenty_one
#check T21.FirstLayers.layer_two
#check T21.Antichains.layer_antichains
#check T21.Marked.marked_moment
#check T21.HighLayers.six
#check T21.SymReplay.posets_checked
#check T21.Wheels.layer_three
#check T21.WheelTriples.layer_four
#check T21.WheelFour.layer_five
#check T21.WheelSum.layer_three
#check T21.TupleSums.layer_four
#check T21.TupleSums.layer_five
#check T21.Rows.w21_2340
#check T21.Crosscheck.equivalent
#print T21.Crosscheck.Computations

#print axioms T21.Transform.stirling_succ
#print axioms T21.Transform.stirling21
#print axioms T21.VerifiedCounts.solve_correct
#print axioms T21.VerifiedCounts.compute_correct
#print axioms T21.Executable.coeff_correct
#print axioms T21.Executable.correct
#print axioms T21.General.posets_four
#print axioms T21.General.posets_five
#print axioms T21.General.posets_six
#print axioms T21.General.posets_seven
#print axioms T21.General.posets_eight
#print axioms T21.Executable.four
#print axioms T21.Executable.five
#print axioms T21.Executable.six
#print axioms T21.Executable.seven
#print axioms T21.Executable.eight
#print axioms T21.FirstLayers.layer_formula
#print axioms T21.FirstLayers.layer_one
#print axioms T21.FirstLayers.layer_two
#print axioms T21.Antichains.layer_antichains
#print axioms T21.Marked.marked_moment
#print axioms T21.MomentInputs.evaluate_eq
#print axioms T21.MomentFast.compute_eq
#print axioms T21.MomentFive.next_eq
#print axioms T21.MomentFive.small
#print axioms T21.HighLayers.correct
#print axioms T21.HighLayers.six
#print axioms T21.Replay.check_sound
#print axioms T21.Replay.accepts_sound
#print axioms T21.Replay.Sample.posets_three
#print axioms T21.Replay.Sample.wrong_graph
#print axioms T21.Replay.Sample.wrong_leaf
#print axioms T21.Replay.Sample.missing
#print axioms T21.Replay.Sample.extra
#print axioms T21.Replay.Sample.out_of_bounds
#print axioms T21.Replay.Five.posets_five
#print axioms T21.Symmetry.rename
#print axioms T21.Symmetry.admissible_cut
#print axioms T21.SymReplay.check_sound
#print axioms T21.SymReplay.posets_checked
#print axioms T21.SplitReplay.prepend_ok
#print axioms T21.SplitReplay.join
#print axioms T21.SplitReplay.root_ok
#print axioms T21.Six.accepted
#print axioms T21.Seven.accepted
#print axioms T21.Eight.accepted
#print axioms T21.Colors.fixed_pair
#print axioms T21.Colors.fixed_pair_count
#print axioms T21.Rotation.Cut.bijection
#print axioms T21.Rotation.rotate
#print axioms T21.Rotation.wheel_count
#print axioms T21.Rotation.wheel_deletion
#print axioms T21.Rotation.symmetry_count
#print axioms T21.GroupSizes.count_of_sizes
#print axioms T21.GroupSizes.dihedral
#print axioms T21.Multinomial.multiplicity
#print axioms T21.WheelSum.mass
#print axioms T21.WheelSum.pairs_by_size
#print axioms T21.Wheels.correct
#print axioms T21.Wheels.certified
#print axioms T21.Wheels.four
#print axioms T21.WheelTriples.correct
#print axioms T21.WheelTriples.small
#print axioms T21.WheelWeights.twenty
#print axioms T21.WheelWeights.small
#print axioms T21.WheelFour.charts
#print axioms T21.WheelFour.balance
#print axioms T21.WheelFour.fixed
#print axioms T21.WheelFour.correct
#print axioms T21.WheelFour.small
#print axioms T21.TupleSums.triples
#print axioms T21.TupleSums.quadruples
#print axioms T21.TupleSums.doubled_exact
#print axioms T21.Disjoint.union_count
#print axioms T21.Disjoint.odd_count
#print axioms T21.Rows.by_certificate
#print axioms T21.Rows.product
#print axioms T21.Reduction.by_layer
#print axioms T21.Reduction.orders_correct
#print axioms T21.Reduction.correct
#print axioms T21.Reduction.independent
#print axioms T21.Reduction.twenty_one
#print axioms T21.Reduction.small
#print axioms T21.Crosscheck.equivalent
#print axioms T21.Crosscheck.actual_totals_of_computations
#print axioms T21.Rows.w21_1417
#print axioms T21.Rows.w21_1892
#print axioms T21.Rows.w21_2157
#print axioms T21.Rows.w21_2160
#print axioms T21.Rows.w21_2284
#print axioms T21.Rows.w21_2288
#print axioms T21.Rows.w21_2340
#print axioms T21.Rows.w20_553
#print axioms T21.Rows.w20_1183
#print axioms T21.Rows.w20_1558
#print axioms T21.Rows.w20_1561
#print axioms T21.Rows.w20_1754
#print axioms T21.Rows.w20_1758
#print axioms T21.Rows.w20_1843
#print axioms T21.Rows.w20_1846

-- Separate the published inputs from the project's three wheel sums.
#print T21.Cited.LowerCounts
#print T21.Cited.WheelChecks
#check T21.Cited.equivalent
#check T21.Cited.totals
#print axioms T21.Cited.inputs
#print axioms T21.Cited.equivalent
#print axioms T21.Cited.totals

-- Use one lower-order sequence at a time. The last two groups stay explicit.
#print T21.StirlingInputs.PastT
#print T21.StirlingInputs.PastP
#check T21.StirlingInputs.numeric
#check T21.StirlingInputs.step
#check T21.StirlingInputs.recover
#check T21.StirlingInputs.past_iff
#check T21.StirlingInputs.difference21
#check T21.StirlingInputs.targets_iff
#check T21.StirlingInputs.equivalent
#check T21.StirlingInputs.totals
#print axioms T21.StirlingInputs.numeric
#print axioms T21.StirlingInputs.step
#print axioms T21.StirlingInputs.recover
#print axioms T21.StirlingInputs.past_iff
#print axioms T21.StirlingInputs.difference21
#print axioms T21.StirlingInputs.targets_iff
#print axioms T21.StirlingInputs.equivalent
#print axioms T21.StirlingInputs.totals
