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
