import Extracted
import Nethermind.PQ.Ethereum.LeanSphincs.Positions
open CIL.Safety

namespace LeanSphincsProof.PositionTree

-- `PositionTree` returns `positionTree` and leaves memory unchanged.
prove_position_tree_run correctness 0

#print axioms correctness

end LeanSphincsProof.PositionTree
