import Cited
import StirlingInputs
import Bridge
import Crosscheck
import Reduction
import ReplayFive
import Rows
import TupleSums

/-!
# Formal results for counting labeled partial orders and topologies

Run lake build for the proofs and lake env lean Audit.lean for their
types and dependencies. Reduction.correct and Executable.correct give
unconditional algorithms. Bridge.RequiredInputs records what remains
for the two decimal totals. CheckTables.lean separately audits the TSVs.
Cited.lean separates the published counts from the three wheel sums.
StirlingInputs.lean replaces the twelve smaller poset counts with topology
counts and proves that the resulting numerical assumptions are equivalent.
-/
